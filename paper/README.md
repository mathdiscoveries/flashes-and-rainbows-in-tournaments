# Programs of the paper

These are the programs of the paper, with the files they read and write. The Lean proofs are in the folder above and do not use them.

| Program | What it does | Named in | Time |
| --- | --- | --- | --- |
| `paper/compute.py` | Hermetic exact computations for Draft 3 of 'Flashes and Rainbows in Edge-Coloured Tournaments: Exact Thresholds t(2, 4) = 8 and t(3, 3) = 9'. | Sections 1, 4, 7 | 1 s |
| `paper/figures/make_architecture.py` | Generate Figure 1: Discovery & Proof Architecture schematic (7.80in x 3.85in, 300 DPI). | not named in the text | 1 s |
| `paper/figures/make_counts.py` | Generate Figure 2: walk-good (= grid) class counts against OEIS A000568 (Panel A), and (3, 3) walk-good counts against the Lean-complete path-good list sizes, which are upper bounds (Panel B). | not named in the text | 1 s |
| `paper/figures/make_hero.py` | Generate wide-banner Page-1 hero figure (1:1 print scale, 6.50in x 1.72in, 300 DPI). | not named in the text | 1 s |
| `paper/ouropen_emit.py` | Zero-dependency value emitter for hermetic `compute.py` scripts. | not named in the text | used by `compute.py` |

## What rests on a program

The paper's list of its claims ties no statement to a program.

## How to run

Go to the folder of a program and start it there with `python3`. The programs with a time were run so, in a fresh copy without their recorded output. They ended without an error and gave the recorded text files here again byte for byte. Pictures were not compared: they, their file sizes and their checksums depend on the drawing library.
They need Python 3 and PIL, matplotlib, numpy.

These files belong to the edition 2026-12-21-v9 of the paper.

## Checksums

`SHA256SUMS` lists every file here; check with `shasum -a 256 -c SHA256SUMS`. These files are copies that differ from the originals the paper was built with:

- `numbers.json`: the name of the file format is neutral and notes of the build are left out. SHA-256 of the original: `dd20bd3dd4a796f37d0b19470a0b469e87700e5635d8c9401f8b3ee47e103d9c`; of this copy: `dda8f174f9cf0b6cebb7d85f330eaa3699aa0f4c9e840bdd9108a4bf4bd3308d`.
- `ouropen_emit.py`: internal names in comments and messages are neutral, and the output always goes beside the script. SHA-256 of the original: `f5a947a8a647e84e2a21dee47c8337de977d36fbbb3e87255c241f7c8753f99d`; of this copy: `941c61859267edf4387ad4a1dba83687dce4241a965b7f071ce4a191ed51f254`.
- `trust-boundary.json`: internal keys are left out and files are named as they lie in this folder; the checksums inside it are those of the originals. SHA-256 of the original: `db7d9ed7d40af2ac8fcf991052df0a0c59738b4bebafdb83c2ae275da2cb8980`; of this copy: `d1798284aa9c8cfa76ee1f87807be60f81c60c232880684780f4caa49d967797`.
