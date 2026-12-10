# Reproduction and scope

Run the following from this directory. Both comparisons were executed with exit status zero.

    python3 check_triangle.py | diff -u check_triangle.out -
    gp -q check_conductor.gp | diff -u check_conductor.out -

The Python script checks exact point counts at the two ordinary reductions, discriminants, the rational model's j-invariant and the CM table comparison. The PARI/GP script independently computes the conductor ideal norm over Q(i), j and both cubic identities. The cross-check was executed independently of the mathematical arguments. Height bounds, Torelli, Shafarevich, Bogomolov, Yamanoi and Faltings finiteness are applied as theorems in the notes; no numerical search is represented as verifying these theorems.

check_triangle.m is an optional Magma version and is **unexecuted**. The isolated Magma connector responded “MCP SSE probe returned 429 from openai.org”. The local magma launcher exited 1 before starting Magma, with empty stdout and terminal error “mkdir /Users/yuansi/.lima/magma: operation not permitted”. Its exact stderr is preserved in check_triangle_magma.err. Neither attempt is a successful certificate. The executed Python and PARI/GP programs supply the required exact arithmetic.

The geometric self-checks distinguished disconnected covers on split families, cross-factor zero/pole collisions, possible shared zeros of different multiplied factors, local parity at infinity, exceptional curves in Yamanoi's degree bound, and parametrization multiplicities. The results about general points do not assert that an isolated rational solution lies on a positive-rank family. The fixed-twist squareclass limit explicitly assumes truncated Vojta. The bounded-contact degree theorem and the curvewise genus and finiteness conclusions are unconditional.
