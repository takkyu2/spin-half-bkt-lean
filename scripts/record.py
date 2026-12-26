#!/usr/bin/env python3
"""Capture one Linux VM run. Read memory only for the launched process and its descendants."""

from collections import Counter
from datetime import datetime, timezone
import json
import os
from pathlib import Path
import re
import resource
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parents[1]
os.chdir(ROOT)
CLOCKS = os.sysconf("SC_CLK_TCK")


def utc():
    return datetime.now(timezone.utc).isoformat(timespec="seconds")


def children(pid):
    # Linux lists the children of each task separately.
    try:
        for f in Path("/proc", str(pid), "task").glob("*/children"):
            try:
                yield from map(int, f.read_text().split())
            except (OSError, ValueError):
                continue
    except OSError:
        return


def sample(root):
    todo = [root]
    rows = []
    seen = set()
    while todo:
        pid = todo.pop()
        if pid in seen:
            continue
        seen.add(pid)
        d = Path("/proc", str(pid))
        todo.extend(children(pid))
        try:
            stat = (d / "stat").read_text().rsplit(") ", 1)[1].split()
            label = (d / "comm").read_text().strip()
            fields = (d / "status").read_text().splitlines()
        except (OSError, IndexError):
            continue
        rss = next((int(r.split()[1]) for r in fields if r.startswith("VmRSS:")), 0)
        try:
            roll = (d / "smaps_rollup").read_text().splitlines()
            pss = next(int(r.split()[1]) for r in roll if r.startswith("Pss:"))
        except (OSError, StopIteration):
            pss = None
        rows.append((label, rss, pss, round((int(stat[11]) + int(stat[12])) / CLOCKS, 2)))
    rows.sort(key=lambda row: (row[0], row[1]))
    return rows


def summarize(path):
    rows = [json.loads(x) for x in path.read_text().splitlines()]
    high = max(sum(p[1] for p in e["processes"]) for e in rows)
    pss = [sum(p[2] for p in e["processes"]) for e in rows
           if all(p[2] is not None for p in e["processes"])]
    counts = [Counter(p[0] for p in e["processes"]) for e in rows]
    info = dict(samples=len(rows), peak_tree_rss_kib=high,
                peak_tree_pss_kib=max(pss, default=None), full_pss_samples=len(pss))
    info["max_processes"] = {n: max(c[n] for c in counts) for n in ("lean", "leanchecker", "con-ron")}
    for name in ("leanchecker", "con-ron"):
        matches = [i for i, c in enumerate(counts) if c[name]]
        if not matches:
            continue
        left = rows[max(0, min(matches)-1)]["sec"]
        right = rows[min(len(rows)-1, max(matches)+1)]["sec"]
        peak = max(p[1] for e in rows for p in e["processes"] if p[0] == name)
        info[name] = dict(before_sec=left, after_sec=right, samples=len(matches),
                          window_sec=round(right-left, 3), peak_rss_kib=peak)
    return info


def capture(action, directory):
    if action not in ("verify", "compare"):
        raise SystemExit("expected verify or compare")
    dest = Path(directory).resolve()
    if not dest.is_relative_to((ROOT / ".lake/audit").resolve()):
        raise SystemExit("save the run in a new subdirectory of .lake/audit")
    dest.mkdir(parents=True, exist_ok=True)
    raw = dest / (action + ".raw")
    events = dest / (action + ".jsonl")
    log = dest / (action + ".log")
    metrics = dest / (action + ".json")
    script = f"scripts/{action}.sh"
    obj = dict(command=script, start_utc=utc())
    runenv = os.environ.copy()
    runenv["TMPDIR"] = str(dest)
    t0 = time.monotonic()
    with raw.open("xb") as out, events.open("x", encoding="utf-8") as stream:
        proc = subprocess.Popen([script], stdin=subprocess.DEVNULL, stdout=out,
                                stderr=subprocess.STDOUT, env=runenv)
        while True:
            stamp = round(time.monotonic()-t0, 3)
            row = dict(sec=stamp, processes=sample(proc.pid))
            print(json.dumps(row, separators=(",", ":")), file=stream, flush=True)
            try:
                proc.wait(timeout=1.5)
                break
            except subprocess.TimeoutExpired:
                pass
        print(json.dumps(dict(sec=round(time.monotonic()-t0, 3), processes=[])),
              file=stream, flush=True)
    usage = resource.getrusage(resource.RUSAGE_CHILDREN)
    obj.update(exit_code=proc.returncode, end_utc=utc(), wall_sec=round(time.monotonic()-t0, 3),
               user_sec=round(usage.ru_utime, 3), system_sec=round(usage.ru_stime, 3),
               maxrss_kib=usage.ru_maxrss)
    obj.update(summarize(events))
    message = raw.read_text(errors="replace").replace(str(ROOT), "$PROJECT")
    message = message.replace(str(Path.home()), "$HOME")
    message = re.sub(r"\x1b\[[0-9;?]*[A-Za-z]", "", message)
    message = "\n".join(line.rstrip() for line in message.splitlines()).rstrip() + "\n"
    log.write_text(message)
    if action == "verify":
        match = re.search(r"^Build directory: (\.lake/verify-[a-zA-Z0-9_-]+)$", message, re.M)
        if match:
            src = Path(match[1], "sources.sha256")
            if src.is_file():
                (dest / "sources.sha256").write_bytes(src.read_bytes())
    metrics.write_text(json.dumps(obj, indent=2) + "\n")
    print(metrics.read_text(), end="")
    print(message[-1600:], end="")
    if proc.returncode:
        raise SystemExit(proc.returncode)
    if action == "compare":
        required = ["con-ron", "Lean default"]
        if re.findall(r"^Running (.+) kernel on solution$", message, re.M) != required:
            raise SystemExit("unexpected list of replay kernels")
        if re.findall(r"^(.+) kernel accepts the solution$", message, re.M) != required:
            raise SystemExit("missing kernel acceptance")
    elif "All local Lean checks passed" not in message:
        raise SystemExit("missing verification completion")


if __name__ == "__main__":
    if len(sys.argv) != 3:
        raise SystemExit("usage: scripts/record.py verify|compare .lake/audit/RUN | summarize FILE.jsonl")
    if sys.argv[1] == "summarize":
        print(json.dumps(summarize(Path(sys.argv[2])), indent=2))
    else:
        capture(*sys.argv[1:])
