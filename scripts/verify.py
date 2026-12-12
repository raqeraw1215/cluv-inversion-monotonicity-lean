"""Rebuild, check the lock file, audit declarations, and replay the proofs."""
import hashlib
import json
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parents[1]
LOG = ROOT / "logs"
LOG.mkdir(exist_ok=True)


def run(out, *cmd):
    print(" ".join(cmd), flush=True)
    result = subprocess.run(cmd, cwd=ROOT, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT, encoding="utf-8")
    print("$", *cmd, file=out)
    out.write(result.stdout)
    print(f"Exit code {result.returncode}", file=out, flush=True)
    result.check_returncode()
    return result.stdout


def check(ok, msg):
    if not ok:
        raise RuntimeError(msg)


def verify():
    lean_files = [ROOT / "CLUV.lean", ROOT / "Audit.lean", ROOT / "scripts/Replay.lean"]
    lean_files += sorted((ROOT / "CLUV").glob("*.lean"))
    for path in lean_files:
        src = path.read_text(encoding="utf-8")
        check(not re.search(r"\b(sorry|admit|sorryAx|axiom|unsafe|native_decide)\b", src),
              f"Unexpected declaration or tactic in {path}")
    files = lean_files + [ROOT / rel for rel in (
        "lean-toolchain", "lakefile.toml", "lake-manifest.json",
        "scripts/verify.py", "scripts/verify_two.py")]
    with (LOG / "sources.sha256").open("w", encoding="utf-8", newline="\n") as out:
        for path in sorted(files):
            print(hashlib.sha256(path.read_bytes()).hexdigest(),
                  path.relative_to(ROOT).as_posix(), sep="  ", file=out)
    with (LOG / "build.log").open("w", encoding="utf-8") as out:
        print("Project build directory present at start =", (ROOT / ".lake/build").exists(),
              file=out)
        print("Source scan passed.", file=out)
        check("version 4.24.0," in run(out, "lean", "--version"), "Unexpected Lean version")
        run(out, "lake", "--version")
        run(out, "lake", "build")
        lock = json.loads((ROOT / "lake-manifest.json").read_text(encoding="utf-8-sig"))
        for dep in lock["packages"]:
            folder = ".lake/packages/" + dep["name"]
            rev = run(out, "git", "-C", folder, "rev-parse", "HEAD").strip()
            check(rev == dep["rev"], "Revision mismatch in " + folder)
            changes = run(out, "git", "-C", folder, "status", "--porcelain", "-uno")
            check(not changes.strip(), "Tracked changes in " + folder)
        print("All dependency revisions checked.", file=out)
    with (LOG / "axioms.log").open("w", encoding="utf-8") as out:
        result = run(out, "lake", "env", "lean", "Audit.lean")
        report = dict(re.findall(r"'([\w.]+)' depends on axioms: \[([^\]]*)\]", result))
        expected = {"propext", "Classical.choice", "Quot.sound"}
        for name in ("CLUV.monotonicity", "CLUV.first_rank_sum", "CLUV.monotonicity_le_two"):
            check(set(report[name].split(", ")) == expected, f"Unexpected axioms for {name}")
        check(len(report) == 28 and all(set(x.split(", ")) <= expected for x in report.values()),
              "Check the extended axiom report")
    with (LOG / "replay.log").open("w", encoding="utf-8") as out:
        result = run(out, "lake", "env", "lean", "--run", "scripts/Replay.lean")
        modules = set(re.findall(r"^Checked (\S+) ", result, re.M))
        want = {"CLUV"} | {"CLUV." + p.stem for p in (ROOT / "CLUV").glob("*.lean")}
        check(modules == want and "Kernel replay succeeded" in result, "Incomplete replay")
    print("Build, dependency checks, axiom audit and replay passed.")


if __name__ == "__main__":
    verify()

