# Cryptographic Timestamp Proof — paper_profinite-rigidity-free-groups (v3)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_profinite-rigidity-free-groups (v3)`
- **Proof Package Generated:** `2026-12-23 13:17:42 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `679af0adbabec61baedcf2915b6961b45a5ae8916df591cebc19d8f695a155ea`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 13:17:12 UTC** (signed by DigiCert, serial `0xAB5150AEB935D3E49B97F9CCAB174DEF`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 13:17 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `profinite_rigidity_free_groups_v3.pdf` | 644,218 | `c04a9b7c0a55a8c84f1c9be7f8e7fadfc3a7403521dc7e448a29d692240a8b4d` |
| `profinite_rigidity_free_groups_v3_source.zip` | 33,929 | `e6392c767700df1b0b6b537374ce241741a836a732e511df0099933e5a1ceba3` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `679af0adbabec61baedcf2915b6961b45a5ae8916df591cebc19d8f695a155ea`) at **`2026-12-23 13:17:12 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `profinite_rigidity_free_groups_v3.pdf.tsr` certifies `profinite_rigidity_free_groups_v3.pdf` (SHA-256 `c04a9b7c0a55a8c84f1c9be7f8e7fadfc3a7403521dc7e448a29d692240a8b4d`) at **`2026-12-23 13:17:12 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `679af0adbabec61baedcf2915b6961b45a5ae8916df591cebc19d8f695a155ea`) — **Pending Bitcoin confirmation — submitted 2026-12-23 13:17 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `profinite_rigidity_free_groups_v3.pdf.ots` certifies `profinite_rigidity_free_groups_v3.pdf` (SHA-256 `c04a9b7c0a55a8c84f1c9be7f8e7fadfc3a7403521dc7e448a29d692240a8b4d`) — **Pending Bitcoin confirmation — submitted 2026-12-23 13:17 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://zenodo.org/records/25566998
- **GitHub:** https://github.com/david44hello/paper_profinite-rigidity-free-groups/tree/v3
- **Wayback Machine** (`https://zenodo.org/records/25566998`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Wayback Machine** (`https://github.com/david44hello/paper_profinite-rigidity-free-groups/tree/v3`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Software Heritage** (`https://github.com/david44hello/paper_profinite-rigidity-free-groups`): `unavailable` (Best-effort ping did not complete within 6s (URLError: <urlopen error [Errno -3] Temporary failure in name resolution>))

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `profinite_rigidity_free_groups_v3.pdf` and `profinite_rigidity_free_groups_v3.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
