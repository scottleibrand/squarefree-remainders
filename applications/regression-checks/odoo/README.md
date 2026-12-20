# Odoo GS1 Data Matrix punctuation

Candidate compatibility fixes for [odoo/odoo#238072](https://github.com/odoo/odoo/issues/238072). Each patch includes a regression test. Choose the patch for your checkout and apply it from the Odoo repository root with `git apply /path/to/odoo-19.patch`, substituting the matching filename.

| Odoo | Patch | Checked against | Integration |
|---|---|---|---|
| 18.0 | [odoo-18.patch](odoo-18.patch) | [c15bbc7](https://github.com/odoo/odoo/tree/c15bbc7be570d80163bc73eb95ba89c00d17d3bf) | Register the fix in the startup sequence. |
| 19.0 | [odoo-19.patch](odoo-19.patch) | [88d9e5d](https://github.com/odoo/odoo/tree/88d9e5df267f08be1e15148d2b762e2d7e456af4) | Use automatic module discovery. |
| 20.0 | [odoo-20.patch](odoo-20.patch) | [46dda3e](https://github.com/odoo/odoo/tree/46dda3e046fcfd29c75b6ed13cdfbe9cee04a612) | Use automatic discovery and the relocated barcode test module. |

## What goes wrong

The C40 Shift 2 punctuation table skips digits between `/` and `:`. Affected versions of ReportLab count those ten digits, so seven characters from `:` through `@` get values ten too large. For example, `<` gets 27 instead of 17. The Odoo patch checks how the registered ECC200DataMatrix widget encodes `:` and only installs the correction when it returns the affected value. It delegates all other characters to the existing encoder.

## Reproduction and limits

Both serials in the issue (`5eII<s` and `5>sdFg`) failed in the unmodified pipeline. In a separate synthetic Inventory example, both `LOT;1234` and `LOT_1234` were parsed as `LOT_1234`. With the correction, both ZXing-C++ and libdmtx recovered the intended punctuation. These tests used software readers and generated images. They did not involve physical scanners or live inventory.

The first example still yields raw scanner output ending in an extra NUL byte. This change only fixes punctuation. To verify the change, run `TestBarcode.test_datamatrix_punctuation` and compare the scanned identifiers with the printed serials. Inspect raw bytes separately from Odoo's cleaned values.

The widget test failed on all seven affected characters before the change and passed for all seven plus the adjacent controls on ReportLab 4.1.0 and 5.1.3 after the change. Each diff was checked against the files in the linked Odoo revision.

OpenAI Codex generated the fixes, tests and notes. The patches are supplied under [Odoo's LGPLv3 license](LICENSE). See [COPYRIGHT](COPYRIGHT) for attribution.
