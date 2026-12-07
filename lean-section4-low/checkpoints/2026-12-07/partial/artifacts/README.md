# Selected subproof artifacts

These artifacts cover individual finite parts and one spectral branch. The checkpoint's whole-row count is given in the [checkpoint README](../../README.md).

| Artifact | Published item |
| --- | --- |
| [Row 74, Sub8](row074-sub8/) | Exact frozen Lean source for the accepted spectral branch |
| [Row 81, Part38](row081-part38/) | Accepted compiled terminal module |
| [Row 81, Part39](row081-part39/) | Accepted compiled terminal module |
| [Row 83, Part23](row083-part23/) | Accepted compiled terminal module |

Run `sha256sum -c SHA256SUMS` from this directory. Each public receipt records the artifact hash and the SHA-256 fingerprint of the original acceptance seal. The selected compiled modules require their exact transitive import overlays for independent replay. See the [checkpoint replay instructions](../../README.md#verify-and-replay) for the pinned Lean toolchain and replay helper.
