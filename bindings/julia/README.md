# Reserved julia interface

ccall and JLL distribution; column-major layouts with explicit strides and ownership.

No runtime code in round 0001. All public operations must map to the common Rust model contract; binding layers must not reimplement algorithms.
