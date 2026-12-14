# Reserved python interface

PyO3/NumPy, maturin; Python-facing arrays use (n,d) coordinates, optional strided input and explicit memory ownership.

No runtime code in round 0001. All public operations must map to the common Rust model contract; binding layers must not reimplement algorithms.
