# Check your adaptive protocol

This walkthrough checks a two-stage adaptive design with `adaptcert-check`. It then changes one
field at a time to show four common ways an adaptive design loses type I error control, and ends
with two published trials whose posted documents fail one of the checker's conditions.

You need `adaptcert-check` on your `PATH` (a
[release binary](https://github.com/yangleicq/adaptcert/releases/latest) or
`cd lean && lake build adaptcert-check`, see the [README](../README.md#quick-start)) and
[`jq`](https://jqlang.org/). Run the commands from the repository root. The checker prints JSON;
the `jq` filters below pick out the fields discussed.

## 1. Describe the design

A seamless Phase 2/3 trial compares two doses (arms A and B) with a shared control at one-sided
level α = 2.5%. After stage 1 an unblinded interim may drop an arm and re-estimate the sample size.
Each hypothesis is tested by an inverse-normal combination of its stage-wise p-values with the
prespecified information fraction t = 25/169 (weights 5/13 and 12/13), and multiplicity is
controlled by the Holm procedure, written as a graph that passes the full level of a rejected
hypothesis to the other. This is
[`protocols/ai11-valid-two-arm-selection.json`](protocols/ai11-valid-two-arm-selection.json):

```json
{
  "protocol": {
    "name": "ai-valid-two-arm",
    "alpha": {"num": 1, "den": 40},
    "hypotheses": [
      {"name": "arm A vs control", "stage1_cutoff": "prefixed"},
      {"name": "arm B vs control", "stage1_cutoff": "prefixed"}
    ],
    "closure": {
      "type": "graph",
      "weights": [{"num": 1, "den": 2}, {"num": 1, "den": 2}],
      "transitions": [[{"num": 0, "den": 1}, {"num": 1, "den": 1}],
                      [{"num": 1, "den": 1}, {"num": 0, "den": 1}]]
    },
    "combination": {"type": "inverse_normal",
                    "weights": {"type": "fixed", "t": {"num": 25, "den": 169}}},
    "cohorts": ["stage1", "stage2"],
    "interim_reads": ["stage1"],
    "stage2_uses": ["stage2"],
    "adaptations": ["drop_arms", "sample_size"]
  }
}
```

Numbers are exact rationals `{"num": …, "den": …}`. The fields say what the proofs need to know:

| Field | Meaning |
|---|---|
| `alpha` | One-sided level for strong family-wise error control |
| `hypotheses[].stage1_cutoff` | `prefixed`: the stage-1 analysis uses data up to a cut-off fixed before the interim; `after_interim`: the cut-off depends on the interim decision |
| `closure` | How each intersection of hypotheses is tested: `graph`, `explicit` intersection tests, `co_primary`, `simes` or `dunnett` |
| `combination` | Inverse normal with a `fixed` information fraction or one chosen at the interim (`interim_choice`), or Bauer–Köhne Fisher |
| `cohorts`, `interim_reads`, `stage2_uses` | Which groups of patients exist, which the interim looks at, and which enter the stage-2 statistics |
| `adaptations` | What the interim may change; only `reallocate` (of hypothesis weights or conditional error) changes the proof obligations |

The README section [Protocol checker](../README.md#protocol-checker-adaptcert-check) lists every
field and option.

## 2. Run the checker

```console
$ adaptcert-check < examples/protocols/ai11-valid-two-arm-selection.json \
    | jq '{verdict, proved, assumptions: [.assumptions[].id], out_of_scope}'
{
  "verdict": "CERTIFIED",
  "proved": [
    "checkProtocol_eq_nil_iff",
    "certifyFast_sound",
    "protocol_sound_invNormal",
    "invNormal_law",
    "tail_superUniform",
    "flow_map_eq",
    "adaptive_graph_nonadaptive_fwer_le"
  ],
  "assumptions": [
    "declared_dataflow",
    "declared_adaptations",
    "one_sided_tests",
    "cohort_independence",
    "interim_rule_measurable",
    "stage1_null_normal",
    "stage2_null_marginal",
    "dropped_arms"
  ],
  "out_of_scope": [
    "operational bias",
    "model misspecification",
    "missing data",
    "analysis software correctness"
  ]
}
```

A certificate has three parts:

- **`proved`**: the Lean theorems it rests on. `protocol_sound_invNormal` states that every
  protocol of this kind controls the strong FWER at its `alpha` in every realization its structure
  admits, whatever the interim rule chooses.
- **`assumptions`**: what the theorems take as given and the checker cannot verify. Each entry has a
  `statement`; for example, `cohort_independence` says the stage-2 patients are new or independent
  patients, and `declared_dataflow` says the description matches what the analysis actually does.
- **`out_of_scope`**: what a certificate does not address.

## 3. Four ways to lose type I error control

Each change below edits one field of the certified protocol with `jq` and pipes the result to the
checker. Every rejection names its failed condition (`id`), its `basis` and the Lean theorem that
justifies it. Basis `counterexample` means the theorem proves that some realization of the same
kind has error above `alpha`; `condition_unmet` means a sufficient condition of the soundness
theorem fails.

| Change | Rejection (`basis`) | Error in a Lean counterexample |
|---|---|---|
| Stage 2 reuses the patients the interim read | `info_leak` (`counterexample`) | 2α (`pipeline_inflates`) |
| The interim chooses the combination weights | `data_dependent_weights` (`counterexample`) | 2α − α² (`dataDependentWeights_inflates`) |
| An intersection hypothesis has no test | `closure_incomplete` (`condition_unmet`) | 2α − α², even without adaptation (`omitClosure_fwer_inflates`) |
| A stage-1 cut-off depends on the interim decision | `stage1_cutoff_design_dependent` (`counterexample`) | above α (`cutoff_check_necessary`) |

### Reusing the patients the interim read

In an event-driven trial it is tempting to let the final analysis include every patient, including
the stage-1 patients whose data drove the interim decision:

```console
$ jq '.protocol.stage2_uses = ["stage1", "stage2"]' examples/protocols/ai11-valid-two-arm-selection.json \
    | adaptcert-check | jq '.violations[] | {id, basis, witness_theorem}'
{
  "id": "info_leak",
  "basis": "counterexample",
  "witness_theorem": "AdaptCert.flow_check_necessary"
}
```

The stage-2 p-value is then no longer uniform given the interim data (*p-clud* fails). Use
`"stage2_uses": ["stage2"]`, or, for an event-driven design, stage-wise log-rank increments:
adding `"stage2_statistic": {"type": "logrank_increments",
"decision_uses_only_interim_statistics": true}` certifies the design, with
`independent_increments` and `decision_uses_only_interim_statistics` listed as assumptions.

### Choosing the combination weights at the interim

```console
$ jq '.protocol.combination.weights = {"type": "interim_choice",
        "options": [{"num": 25, "den": 169}, {"num": 1, "den": 2}]}' \
    examples/protocols/ai11-valid-two-arm-selection.json \
    | adaptcert-check | jq '.violations[] | {id, basis, witness_theorem}'
{
  "id": "data_dependent_weights",
  "basis": "counterexample",
  "witness_theorem": "AdaptCert.dataDependentWeights_inflates"
}
```

Re-estimating the sample size is allowed; re-weighting the stages with it is not. Weights computed
from the realized stage sizes, as in "w = √(n₁/(n₁+n₂)) with the new n₂", are this mistake.

### Omitting an intersection test

A graph always defines a test for every intersection. Written out as explicit tests, it is easy to
forget one, here the test of "neither dose works":

```console
$ jq '.protocol.closure = {"type": "explicit", "intersections": [
        {"set": [0], "weights": [{"num": 1, "den": 1}]},
        {"set": [1], "weights": [{"num": 1, "den": 1}]}]}' \
    examples/protocols/ai11-valid-two-arm-selection.json \
    | adaptcert-check | jq '.violations[] | {id, basis, witness_theorem}'
{
  "id": "closure_incomplete",
  "basis": "condition_unmet",
  "witness_theorem": "AdaptCert.protocol_sound_invNormal"
}
```

Each dose is then tested at the full α as if it were the only one. Adding
`{"set": [0, 1], "weights": [{"num": 1, "den": 2}, {"num": 1, "den": 2}]}` restores the certificate.

### Letting the interim move a stage-1 cut-off

```console
$ jq '.protocol.hypotheses[1].stage1_cutoff = "after_interim"' \
    examples/protocols/ai11-valid-two-arm-selection.json \
    | adaptcert-check | jq '.violations[] | {id, basis, witness_theorem}'
{
  "id": "stage1_cutoff_design_dependent",
  "basis": "counterexample",
  "witness_theorem": "AdaptCert.cutoff_check_necessary"
}
```

A typical case is a secondary endpoint followed "until the end of the trial", when the interim can
extend the trial: the stage-1 statistic then depends on the interim decision (Magirr et al. 2016).

## 4. Two published trials

The corpus in [`protocols/`](protocols/) encodes trials from their posted protocols and statistical
analysis plans, with the quoted passages in each file's `description`. Two rejections match the
mistakes above.

**IMPACT** (hCT-MSC in autism, NCT04089579;
[`protocols/real10-hctmsc.json`](protocols/real10-hctmsc.json)). The protocol writes its
inverse-normal weights as w_i = √(n_i/(n₁+n₂)), where n₂ is the sample size its re-estimation
chooses, while its own conditional error function uses equal weights:

```console
$ adaptcert-check < examples/protocols/real10-hctmsc.json | jq -r '.violations[] | .id, .message'
data_dependent_weights
the information fraction is chosen at the interim from stage-1 data; the combination statistic need not be N(0,1) under the null and the Type I error can inflate
```

**MACiTEPH secondaries** (NCT04271475;
[`protocols/real02-maciteph-hierarchy.json`](protocols/real02-maciteph-hierarchy.json)). The
primary hypothesis is certified
([`real01-maciteph-primary.json`](protocols/real01-maciteph-primary.json)), but the key secondary,
time to clinical worsening, is followed until "the last participant completed Week 28", a time set
by the interim sample-size decision:

```console
$ adaptcert-check < examples/protocols/real02-maciteph-hierarchy.json | jq -r '.violations[].id'
stage1_cutoff_design_dependent
```

A rejection says that the design *as written* fails a sufficient condition of the proofs, not that
the trial's error rate is inflated: the full statistical analysis plans may resolve both. In each
case the rejection names the change that would certify the design: a prespecified information
fraction for IMPACT, and a stage-1 follow-up cut-off fixed before the interim for MACiTEPH.

## 5. Where to go next

- [`results.md`](results.md) lists the verdicts for all 57 protocols in the corpus;
  `examples/run_eval.sh` reruns them.
- The README sections [Trust boundary](../README.md#trust-boundary) and
  [What is proved](../README.md#what-is-proved-leanadaptcert) say what a certificate guarantees
  and which theorem each check rests on.
- Designs the description language cannot express (three or more stages, intersection tests
  combined stage by stage, Hochberg) get no verdict; the paper's Section 5.2 lists those found in
  the screens.
