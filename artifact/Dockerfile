# adaptcert artifact. Build from the repository root:
#   docker build -f artifact/Dockerfile -t adaptcert-artifact .
# Works natively on linux/amd64 and linux/arm64 (elan fetches the matching Lean toolchain).
FROM ubuntu:24.04

ENV DEBIAN_FRONTEND=noninteractive \
    ELAN_HOME=/opt/elan \
    PATH=/opt/elan/bin:/usr/local/bin:/usr/bin:/bin

RUN apt-get update \
 && apt-get install -y --no-install-recommends ca-certificates curl git build-essential xz-utils python3 \
 && rm -rf /var/lib/apt/lists/*

# Lean toolchain manager; the toolchain itself is installed from lean-toolchain below.
RUN curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh \
      | sh -s -- -y --default-toolchain none

WORKDIR /artifact

# ---- Lean project: heavy layers first so edits to the corpus never invalidate them -----------
COPY lean/lean-toolchain lean/lakefile.toml lean/lake-manifest.json lean/
RUN cd lean \
 && elan toolchain install "$(cat lean-toolchain)" \
 && elan default "$(cat lean-toolchain)" \
 && lake exe cache get          # pinned Mathlib and dgptype sources, prebuilt Mathlib .olean files

COPY lean/ lean/
RUN cd lean && lake build       # AdaptCert library (all proofs) + adaptcert-check executable

# ---- Evaluation corpus and driver -------------------------------------------------------------
COPY examples/ examples/
COPY artifact/reproduce.sh /artifact/reproduce.sh
RUN chmod +x /artifact/reproduce.sh

CMD ["./reproduce.sh"]
