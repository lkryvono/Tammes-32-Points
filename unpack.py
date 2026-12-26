#!/usr/bin/env python3
"""Unpack the data modules of the certificates and compare all Lean modules with the manifest.

    python3 unpack.py              unpack the archives, then check all modules
    python3 unpack.py --check      only check the modules
    python3 unpack.py --clean      remove the unpacked modules again

The data modules are stored in the archives Certificates/*.tar.xz. Lean needs them as .lean files in LeanCode/N32,
and this program writes these files. The file Certificates/MANIFEST.sha256 holds the SHA-256 of every module below
LeanCode, of a data module in its unpacked form, in the format of sha256sum.
The program needs Python 3 and its standard library only.
"""
import argparse
import glob
import hashlib
import os
import sys
import tarfile
from concurrent.futures import ProcessPoolExecutor

ROOT = os.path.dirname(os.path.abspath(__file__))
TARGET = "LeanCode/N32/"


def manifest():
    entries = {}
    with open(os.path.join(ROOT, "Certificates", "MANIFEST.sha256"), encoding="utf-8") as f:
        for line in f:
            digest, name = line.rstrip("\n").split("  ", 1)
            entries[name] = digest
    return entries


def digest_of(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def unpack(job):
    """Write the modules of one archive; a module that is there with the right digest is kept."""
    archive, clean = job
    entries, bad, count = manifest(), [], 0
    with tarfile.open(archive, "r:xz") as tar:
        for member in tar:
            digest = entries.get(TARGET + member.name)
            if digest is None or not member.isfile():
                bad.append("%s: %s is not in the manifest" % (archive, member.name))
                continue
            path = os.path.join(ROOT, *(TARGET + member.name).split("/"))
            if clean:
                if os.path.exists(path):
                    os.remove(path)
                    count += 1
                continue
            if os.path.exists(path) and digest_of(path) == digest:
                continue
            data = tar.extractfile(member).read()
            if hashlib.sha256(data).hexdigest() != digest:
                bad.append("%s: %s differs from the manifest" % (archive, member.name))
                continue
            os.makedirs(os.path.dirname(path), exist_ok=True)
            with open(path + ".part", "wb") as f:
                f.write(data)
            os.replace(path + ".part", path)
            count += 1
    return count, bad


def check(job):
    name, digest = job
    path = os.path.join(ROOT, *name.split("/"))
    if not os.path.exists(path):
        return "missing: " + name
    if digest_of(path) != digest:
        return "differs from the manifest: " + name
    return None


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--check", action="store_true", help="only compare the modules with the manifest")
    parser.add_argument("--clean", action="store_true", help="remove the unpacked modules")
    parser.add_argument("--jobs", type=int, default=os.cpu_count(), help="number of processes")
    args = parser.parse_args()
    errors = []
    with ProcessPoolExecutor(args.jobs) as pool:
        if not args.check:
            archives = sorted(glob.glob(os.path.join(ROOT, "Certificates", "*.tar.xz")), key=lambda a: -os.path.getsize(a))
            total = 0
            for count, bad in pool.map(unpack, [(a, args.clean) for a in archives]):
                total += count
                errors += bad
            print("%d modules %s %d archives." % (total, "removed, listed in" if args.clean else "written from", len(archives)))
        if not args.clean:
            entries = sorted(manifest().items())
            errors += [e for e in pool.map(check, entries, chunksize=16) if e]
            if not errors:
                print("All %d modules agree with the manifest." % len(entries))
    for e in errors[:20]:
        print(e, file=sys.stderr)
    if errors:
        sys.exit("%d errors." % len(errors))


if __name__ == "__main__":
    main()
