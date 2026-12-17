# Competitor benchmark: Zigolean ReleaseFast walk vs simdjson and yyjson

**Measured 5 December 2026 on the release worker.** Same corpus as `Benchmark/RECORD.md`; the manifest hashes match. Ratios are **Zigolean walk median ÷ competitor median**; lower is faster.

| Document | Zigolean walk ns | simdjson 5.0.5 parse-only | simdjson 5.0.5 parse+digest | yyjson 0.13.0 parse-only | yyjson 0.13.0 parse+digest |
| --- | ---: | ---: | ---: | ---: | ---: |
| `api-64k.json` | 31,938 | 1.031× | 0.589× | 0.981× | 0.511× |
| `config-16k.json` | 8,463 | 0.802× | 0.470× | 1.622× | 0.677× |
| `escaped-32k.json` | 14,822 | 1.118× | 0.913× | 1.639× | 1.014× |
| `geo-64k.json` | 81,762 | 1.238× | 0.870× | 1.582× | 1.037× |
| `log-64k.json` | 24,678 | 1.072× | 0.725× | 1.021× | 0.554× |
| `unicode-32k.json` | 16,204 | 1.348× | 0.920× | 1.579× | 0.714× |
| `dense-1m.json` | 845,849 | 1.186× | 0.644× | 1.527× | 0.903× |
| `escaped-1m.json` | 874,402 | 1.132× | 1.015× | 1.031× | 0.852× |
| `nested-1m.json` | 1,351,578 | 1.100× | 0.366× | 1.057× | 0.401× |
| `numeric-1m.json` | 1,152,800 | 0.635× | 0.557× | 0.797× | 0.677× |
| **Median** | | **1.109×** | **0.684×** | **1.292×** | **0.696×** |

## Method and provenance

- **Host:** AMD EPYC 9B45, 16 processors, Linux 6.18.64 x86_64; timings pinned to CPU 0 with `taskset`. Load average was **0.29** before and after the comparator runs (1-minute), with no build running.
- **Zigolean:** the R7 `walk-zig` arm, 5 rounds × 21 repetitions, medians from `Zigolean/ReleaseFast/Benchmark/expected/timings-fast.tsv` recorded on the same host and corpus (item `32d6d71`). It includes the shared C staging and emits the packed tape.
- **simdjson 5.0.5:** built on the same host from the 5.0.5 source headers against the pinned 5.0.5 library; `digest-bench`, 21 repetitions, active kernel `icelake` (AVX-512). `parse-only` is `dom::parser::parse`; `parse+digest` additionally walks the DOM and folds a 64-bit FNV digest.
- **yyjson 0.13.0:** tarball sha256 `34e0f62a…a0fae`, clang 21.1.8, `-O3 -DNDEBUG -flto`; `yyjson-arm`, 21 repetitions. `parse-only` is `yyjson_read`; `parse+digest` adds the DOM walk and digest; the document is freed outside the timed region.
- **Corpus:** the ten valid documents and `manifest.tsv` of `Benchmark/`: `api-64k`, `config-16k`, `escaped-32k`, `geo-64k`, `log-64k`, `unicode-32k`, `dense-1m`, `escaped-1m`, `nested-1m`, `numeric-1m`. Comparator builds verify each document's bytes and sha256 against that manifest before timing.

## What the ratios do and do not establish

The three arms do **different output work**. Zigolean validates and emits a packed token tape; simdjson and yyjson `parse+digest` validate, build a DOM, walk it and fold one 64-bit digest; `parse-only` constructs no summary at all.

- Against **parse+digest**, Zigolean's median is **0.68× simdjson** and **0.70× yyjson**. This is the closest available output-production comparison, but the outputs differ in kind and the tape carries spans the digest does not.
- Against **parse-only**, Zigolean's median is **1.11× simdjson** and **1.29× yyjson**. That comparison charges Zigolean for output work the competitors are not doing, so it is a lower bound on Zigolean's parser speed, not an equal-work claim.
- No **matched-output** comparison exists yet. A claim that Zigolean is faster or slower than either library at identical output work still requires a comparator arm that emits the same tape (or a Zigolean arm that emits only the digest). Neither is claimed here.

**Session caveat.** The Zigolean rows and the comparator rows are same-host and same-corpus but were not collected in one paired process; the Zigolean rows come from the R7 capture earlier on the same worker. Host state can drift between sessions, so these ratios are less controlled than a paired run.
