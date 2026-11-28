"""Replay the Rule 493 proof against a built, pinned formal-conjectures checkout."""
import argparse
import os
from pathlib import Path
import shutil
import subprocess
import tempfile


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("checkout", type=Path, help="built formal-conjectures at revision 9097e2f")
    parser.add_argument("--lean", type=Path, help="pinned Lean executable, defaults to elan which lean")
    args = parser.parse_args()
    root = args.checkout.absolute()
    revision = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=root, text=True).strip()
    if revision != "9097e2f90e66d2f6244209cb1c07f7120d17ec53":
        parser.error(f"expected formal-conjectures 9097e2f90e66, found {revision}")
    exe = args.lean or Path(subprocess.check_output(["elan", "which", "lean"], cwd=root, text=True).strip())
    if "version 4.33.1" not in subprocess.check_output([exe, "--version"], text=True):
        parser.error("Lean 4.33.1 is required")
    here = Path(__file__).resolve().parent
    libs = [root / ".lake/build/lib/lean"]
    libs += sorted((root / ".lake/packages").glob("*/.lake/build/lib/lean"))
    with tempfile.TemporaryDirectory(prefix="rule493-") as work:
        folder = Path(work)
        statements = folder / "OMAStatements"
        statements.mkdir()
        shutil.copyfile(here.parents[1] / "statements/oeis-a272544.lean", statements / "S_oeis_a272544.lean")
        env = {**os.environ, "LEAN_PATH": os.pathsep.join(map(str, [folder, *libs]))}
        for module in ("OMAStatements/S_oeis_a272544", "HashLife", "Table", "Data", "Checks", "Cert", "Pop", "Proof"):
            if not module.startswith("OMAStatements/"):
                shutil.copyfile(here / f"{module}.lean", folder / f"{module}.lean")
            print(f"Checking {module}", flush=True)
            flags = ["-DautoImplicit=false", "-DrelaxedAutoImplicit=false"] if module == "Proof" else []
            subprocess.run([exe, "-j1", *flags, "-o", f"{module}.olean", f"{module}.lean"],
                           cwd=folder, env=env, check=True)


if __name__ == "__main__":
    main()
