# H3 joint-source certificate for size 27

The unchanged joint source-capacity checker excludes repeated odd support size 27. The size-26 checkpoint contains the unchanged proof of the ordered-prefix partition and its valuation-capacity majorant. The run used the same GCC 14.2.0 UBSan build that proved the size-26 exclusion.

| Quantity | Value |
|---|---:|
| Closed regions | 359,397,335 |
| Largest rounded upper bound | 1.999999999950 |
| Exact rational replay, rounded upward | 1.999999999814 |

The tightest region fixes the ordered prefix
$
(7,11,17,23,29,37,41,47,53,59,61,71,107,151,173)
$
with ten unassigned entries at least 293. The exact rational ceilings are $1.999999999814$, $1.973505839725$, and $1.982593025326$ in the $e_5=2$, $e_5=4$, and $e_5\ge6$ branches respectively.

## Reproduction

From the scratch root, build and run the checkpoint source.

    cd h3_card26_joint_checkpoint
    sha256sum -c SHA256SUMS
    g++ -std=c++17 -O2 -fsanitize=undefined -fno-sanitize-recover=all h3_card_joint_sources.cpp -o h3_card_joint_sources
    ./h3_card_joint_sources 27 > ../reproduced_27.txt
    cmp ../reproduced_27.txt ../h3_card_joint_sources_27.txt
    python -B h3_card26_source_balance.py --search-output ../reproduced_27.txt

The run exited successfully with no UBSan diagnostics. Its source SHA-256 is `f9cc0fd9d7410c6fd34f5e43f7a7714575ad371ed7b5c7d63758bc2a0b07d85c`, the GCC 14.2.0 binary SHA-256 is `208afeb4b5df53bcc625c8ae0b105785134217119ff66a5aa54c78c3c4309d4b`, and the size-27 output SHA-256 is `5a378eed911a9ab02ac47ea8417307053e4c2ae1223f34efed4bd5dd4cbc232e`.

Together with the exclusions through size 26, this gives $|S|\ge28$.
