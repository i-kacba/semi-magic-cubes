# Computational evidence

The files here accompany the mathematical notes and the working paper. The source programs and finite tables document earlier computations. Running the Lean checks does not require rerunning the searches. [Lean replay](../LEAN.md) · [Research notes and index](../notes/README.md)

- The `*.kernel.log` files and other compiler transcripts record individual runs. Typical records contain the Lean and Mathlib versions, source digests and the axioms reported for named declarations. A successful record describes the revision identified by its digest. Some transcripts record earlier unsuccessful attempts. Local paths and machine-specific command lines have been removed from the public copies.
- JSON, JSONL and tabular files store bounded search results and partial grids. Their filenames and companion notes identify the family and cutoff. Run an individual mathematical script from this directory when its documentation uses a bare input filename.
- The axial secant archive includes its recorded SHA-256 digests, totals, gap marks and primitive eight-cube controls. To verify those data, run `sha256sum -c axial-secant-archive-data/SHA256SUMS` from `evidence/`. [Axial secant data](axial-secant-archive-data/)
- The small sextic-class census and its independently reviewed replay materials have their own guide. [Census](../reviewed/SMALL-CLASSES.md)
