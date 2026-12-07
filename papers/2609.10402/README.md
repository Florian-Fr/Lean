# Topological FLM in Lean 4

Formalization of [arXiv:2609.10402v2](https://arxiv.org/abs/2609.10402v2) by Florian Frick, Kaave Hosseini, Eric Myzelev, Arya Narnapatti, and Aliaksei Vasileuski. The Lean development was produced by coding agents. Florian Frick maintains this repository.

From this directory, with [Elan](https://lean-lang.org/install/) installed:

```sh
lake exe cache get
lake build
```

Start with the [result map](RESULTS.md). For checks, run `bash scripts/verify.sh` (build, axiom audit, examples, and kernel replay). After the build, `bash scripts/check-export.sh` independently checks the listed endpoints with Nanoda. The audited declarations use only `propext`, `Classical.choice`, and `Quot.sound`. That audit does not discharge hypotheses in a theorem's signature.

See [NOTICE](NOTICE) for copied or adapted upstream code and [LICENSE](../../LICENSE) for Apache 2.0. The license applies to rights that can be granted; the paper is linked separately.
