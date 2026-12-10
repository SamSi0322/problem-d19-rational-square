# Runtime and input provenance

The direct-run gate was executed on Darwin arm64. The archive was read from this actual path on the execution host:

```
/Users/yuansi/Downloads/magma-linux-mac-m3-ready(3)(4).tar
```

| Check | Observed |
|---|---|
| Archive size before extraction | 418045952 bytes |
| Archive SHA-256 before extraction | `fb1a31dfafe085a08008c523c0af9cf0c457030007abde903ba119b31fd5881f` |
| Encrypted payload member | `payload/magma-2.29-7.tar.gz.enc` |
| Encrypted payload size | 417824000 bytes |
| Encrypted payload SHA-256 | `102677cb7a288f2e79fd2b632007af179de38196765a85980bc8f3100cfde9a3` |
| Extraction directory | `work/magma-delivery/magma-linux-mac-m3` under the execution workspace |
| Executable modes | `run-linux.sh`, `scripts/magma-linux-namespace.sh`, `scripts/safe-extract-tar.py` all `0755` |

The archive was hashed before extraction. Members were checked for absolute paths, path traversal, duplicate destinations and inadmissible member types. Only directories and regular files were admitted. Python's `data` extraction filter was also used. The encrypted payload digest was then verified.

| Actual invocation from the extracted bundle | stdout | stderr (followed by newline) | Exit |
|---|---|---|---:|
| `./run-linux.sh --check` | empty | `run-linux: this direct runner requires Linux` | 1 |
| `./run-linux.sh --smoke` | empty | `run-linux: this direct runner requires Linux` | 1 |

The first failure occurred at the Linux host check, before decryption. The passphrase was never supplied to a process. The six byte-preserving captures were made in the shared workspace under `work/gate/`; the table gives their contents. Neither the proprietary distribution nor a credential is included. The separate Magma connector also failed before returning arithmetic, with `McpServerError: MCP SSE probe returned 429 from openai.org`. No Magma output is credited. The optional Magma comparison in the preceding supplement was unexecuted.

The input research packet was read from the locally available original named `D19_v22_0_2_Final_Breakthrough_Packet.zip` at `/Users/yuansi/fourcorner_v2/submissions/packages/D19_v22_0_2_Final_Breakthrough_Packet.zip`. The transfer of the selected attachment did not complete; the local original matched the attachment name and size. We measured 303558 bytes and SHA-256 `eb9d72e8f33422d2c8ab6462efe88adfb2ec4df18e577f9b536a084562cf8c59`. The attachment metadata supplied no independent digest for this ZIP. The brief was read first. The preceding supplement used two coefficient files from that packet for its symmetric differential certificates. This supplement is organized around the v24 four-root pencil.

The executed arithmetic programs used Python 3.14.7 (including SymPy for the symbolic certificates) and PARI/GP 2.17.4. PARI `ellrank` upper and lower bounds and exact group tests supply the quoted ranks. No analytic rank, BSD or GRH assumption enters these arguments. PARI's rank and torsion documentation is at https://pari.math.u-bordeaux.fr/dochtml/html/Elliptic_curves.html .
