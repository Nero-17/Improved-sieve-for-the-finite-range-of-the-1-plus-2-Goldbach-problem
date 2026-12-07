# Compiled proof object bundles

| Bundle | Compiled objects | Scope |
| --- | ---: | --- |
| [Row 74 Sub8](row074-sub8.zip) | 1,184 | Spectral branch transfer objects |
| [Row 81 Part38](row081-part38.zip) | 60 | `cap373` Sub13 finite part transfer objects |
| [Row 81 Part39](row081-part39.zip) | 59 | `cap373` Sub13 finite part transfer objects |
| [Row 83 Part23](row083-part23.zip) | 19 | Public subset of the `cap401` Sub0 finite part transfer objects |

Use `sha256sum -c SHA256SUMS` to check the ZIP downloads. Extract a ZIP into its own directory and run the same command there to verify its objects. Each bundle contains the objects that were missing on its original target machine. Replaying it requires the remaining exact imports, the pinned Lean toolchain and the [checkpoint replay instructions](../../README.md#verify-and-replay). The [selected artifacts and public receipts](../artifacts/) identify the terminal results and the SHA-256 fingerprints of their original acceptance seals.
