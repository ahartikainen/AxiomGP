# Research registry

For local development, [work-packages.json](work-packages.json) assigns every existing
roadmap subject to a primary agent task group. The queue is a scheduling aid, not
a proof-status register. Run `python3 scripts/agent_tasks.py --open` from the
repository root and `python3 scripts/agent_tasks.py --task WP-P01` for current
scope/module links and acceptance cases. When introducing a new roadmap subject,
assign it to exactly one package and run `python3 scripts/agent_tasks.py --check`.
Read the [development stages](../docs/development-roadmap.md) and
[agent workflow](../docs/agent-workflow.md) before implementation.

`roadmap.json` separates planned families from implemented scoped obligations. Use a short note per new algorithm: precise assumptions, mathematical law, computational complexity, approximation class, counterexamples, original references, recent developments, and comparison packages. The first core focuses on stable shared algebra rather than implementing new research heuristically. The following anchor references identify established methods; the broader 2025–2026 survey from the design discussion should be turned into per-method notes and checked before implementation.

- Rasmussen and Williams (2006), *Gaussian Processes for Machine Learning*: covariance conditioning, marginal likelihood and kernels.
- Cressie (1993), *Statistics for Spatial Data*: variograms and BLUP/kriging.
- Särkkä and Svensson (2023), *Bayesian Filtering and Smoothing*, second edition: filtering/smoothing and nonlinear approximations.
- Lindgren, Rue, Lindström (2011), *An explicit link between Gaussian fields and Gaussian Markov random fields: the stochastic partial differential equation approach*, DOI 10.1111/j.1467-9868.2011.00777.x.
- Foreman-Mackey et al. (2017), *Fast and Scalable Gaussian Process Modeling with Applications to Astronomical Time Series*, DOI 10.3847/1538-3881/aa9332: semiseparable GP.
- Katzfuss and Guinness (2021), *A general framework for Vecchia approximations of Gaussian processes*, DOI 10.1214/19-STS755.
- Solin and Särkkä (2020), *Hilbert space methods for reduced-rank Gaussian process regression*, DOI 10.1007/s11222-019-09886-w.
- Wilson and Nickisch (2015), *Kernel Interpolation for Scalable Structured Gaussian Processes (KISS-GP)*, ICML.
- Higham (2001), *An Algorithmic Introduction to Numerical Simulation of Stochastic Differential Equations*, DOI 10.1137/S0036144500378302.

Round 0002 links related reference scopes in the registry. `reference_L2` denotes a covered reference subject at structural level; `partial_L2` denotes a related verified component with remaining obligations; `planned` is not a completed claim. No new literature survey, external benchmark results or performance claims are asserted.

Round 0003 adds the interdisciplinary research gap list and a dedicated interoperability sub-campaign. The additions marked `planned` are research targets, not claims that the methods are implemented. Use AxiomAD for generic numerical algorithms, AxiomGeo for geometry, and AxiomInfer for general inference. Prefer adapters and shared fixtures over duplicate optimized engines.
