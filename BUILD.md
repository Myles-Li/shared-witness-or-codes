# Rebuild the preprint

[The paper](paper.pdf) is an independent research note. Its use of the [JMLR preprint style](https://github.com/JmlrOrg/jmlr-style-file/blob/f413f638b407af76074813f8f88a82a7a5a81e9d/jmlr2e.sty) implies no submission, acceptance or endorsement. The complete manuscript, including its bibliography, is in `paper.tex`. The verification code, measurements and Lean proof do not require a TeX installation.

## Build from a fresh copy

Use Python 3.11 or newer and Tectonic 0.17.0 on PATH. Check the distribution with `python -B check.py` before replacing any files. From the package root run the following commands. The second command retrieves the unmodified [official style](https://raw.githubusercontent.com/JmlrOrg/jmlr-style-file/f413f638b407af76074813f8f88a82a7a5a81e9d/jmlr2e.sty), checks the bytes and writes a new file. Skip that command if you already have the exact file.

```sh
python -m pip install -r requirements.txt
python -B -c "import sys; from build import STYLE_URL, STYLE_SHA; from urllib.request import urlopen; from hashlib import sha256; data=urlopen(STYLE_URL,timeout=60).read(); sha256(data).hexdigest()==STYLE_SHA or sys.exit('Style hash mismatch'); open('jmlr2e.sty','xb').write(data)"
python -B build.py paper.tex
python -B check_pdf.py paper.pdf
```

The required SHA-256 of `jmlr2e.sty` is `a430a875d561235951800e4e21d2631e18ddf0b369646ec276f43ea5080f27c3`. Preserve LF endings. The build checks this digest independently. The style is obtained separately and retains its upstream notices. [STYLE-LICENSE](STYLE-LICENSE) covers the local build and PDF check helpers and the blank starter from which the manuscript was prepared. See [reuse and provenance](README.md#reuse-and-provenance) for the paper and the research materials.

## Compare with the distributed PDF

The original build used Tectonic 0.17.0+20260731, Python 3.12.14, pypdf 6.21.4 and pdfplumber 0.11.9. Tectonic may download missing TeX resources on first use. With a populated cache, use `python -B build.py --cached --output rebuilt.pdf` and `python -B check_pdf.py rebuilt.pdf` to keep the supplied PDF intact. The scripts use temporary directories for intermediate files.

For the release timestamp, set `SOURCE_DATE_EPOCH` to `1797984000` before running the build. In a POSIX shell use `export SOURCE_DATE_EPOCH=1797984000`. In PowerShell use `$env:SOURCE_DATE_EPOCH='1797984000'`. Without this setting, the default is the modification time of the source. Different timestamps, engine versions or TeX resources can change the PDF digest.

The preprint has 11 pages, nine numbered sections, seven numbered statements and three tables. Check the compiler output and inspect every page. The automatic checks cover common layout problems, embedded fonts, folios and author metadata. Mathematical correctness and the scope of the Lean verification require separate checks. See [Verification.md](Verification.md).
