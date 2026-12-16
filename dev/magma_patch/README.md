# A bug of `GaloisGroup` on reducible polynomials (Magma 2.30-1)

## What happens

For a squarefree but reducible polynomial, `GaloisGroup` can return a group which is too large: the direct
product of the groups of the factors instead of the Galois group of the splitting field. For example, the
splitting field of `f = (x^2-2)*(x^2-8)` is `Q(sqrt(2))`, of degree 2, so the Galois group, as a group of
permutations of the four roots of `f`, has order 2; Magma 2.30-1 returns a group of order 4 both for
`Type:="Complex"` and for `Prime:=3`, and the correct group for `Prime:=5`.

`GaloisGroupConjugation(S,T)`, which is documented to return "a permutation of the roots of S that induces an
isomorphism of the splitting fields", is then fed wrong groups, and

- returns a permutation which does **not** induce such an isomorphism, with no warning, when both groups are
  wrong: for the example above it returns the identity, which matches `sqrt(2)` with `sqrt(2)` but
  `2*sqrt(2)` with `-2*sqrt(2)`;
- fails with an assertion inside the Magma package (`GalIso.m`, line 80, *"Otherwise, at least one of the
  groups is incorrect"*) when one group is correct and the other is not, which is what happens with two runs
  at two different primes — the use the handbook describes.

`mwe_GaloisGroup_reducible.m` reproduces all of this; run it with `magma mwe_GaloisGroup_reducible.m`.

## Why it matters here

`pAdicEmbeddingsData` fixes an identification of an algebraic closure of Qp with C by matching the p-adic and
the complex roots of the Weil polynomial h. When h is reducible, which is the case exactly when the isogeny
class is not simple, the matching returned by `GaloisGroupConjugation` can match the roots of two factors
through different embeddings, and then everything which compares places lying over different factors — the
local signs which decide whether a pair (delta,PHI) is admissible — comes out wrong. The package does not need
the patch below: the local function `galois_group_is_fixed` of `pAdicEmbeddings.m` tests the installed Magma
on the example above, and when the bug is present the matching is computed by the local function
`consistent_matching` instead. See the FIXME in `pAdicEmbeddings.m`.

## Cause, and a one character fix

In `package/Ring/GaloisGrp/Galois.m`, the descent from the direct product of the Galois groups of the factors
to the subdirect product which is the Galois group of `f` is done by `subdir_product` (line 3812 in 2.30-1),
whose sieve keeps the maximal subgroups `X` whose projection to the orbits already treated is onto and whose
projection to the new orbit is **not** onto. Every factor of `f` being irreducible, the Galois group of `f`
projects onto the Galois group of each factor, so the subgroups which have to be tested are exactly those
whose projections are all onto: the sieve discards precisely the subdirect products that it is meant to find,
no candidate is left, and the descent stops at the direct product. Replacing `ne` by `eq` in that sieve, as in
`subdir_product.patch`, gives the correct group in all the examples of the MWE, leaves the irreducible ones
unchanged, and makes `GaloisGroupConjugation` return matchings which do induce isomorphisms of the splitting
fields.

This also explains why the answer depends on the prime: `subdir_product` is called only by
`galois_group_for_all_complex` and by `galois_group_for_all_bad_prime`, that is for `Type:="Complex"` and for
a prime dividing the discriminant of `f`, while for a good prime `galois_group_for_all` uses the residue class
field and returns the correct group. For a reducible Weil polynomial the characteristic p divides the
resultant of two of its factors in all the examples seen, so the affected path is the one taken.

Group orders returned by 2.30-1, and with the patch applied (`[M:Q]` is the degree of the splitting field,
which is the order of the Galois group in each of these examples):

| f | [M:Q] | 2.30-1: Complex, p=3, p=5, p=7 | patched |
|---|---|---|---|
| (x^2-2)(x^2-8) | 2 | 4, 4, 2, 2 | 2, 2, 2, 2 |
| (x^2-2)(x^2-3) | 4 | 4, 4, 4, 4 | 4, 4, 4, 4 |
| (x^2-2)(x^2-3)(x^2-6) | 4 | 8, 8, 4, 4 | 4, 4, 4, 4 |
| (x^2-2)(x^4+1) | 4 | 8, 4, 8, 4 | 4, 4, 4, 4 |
| (x-1)(x^2+3)(x^2+3x+3) | 2 | 4, 4, 2, 2 | 2, 2, 2, 2 |
| x^4+1 | 4 | 4, 4, 4, 4 | 4, 4, 4, 4 |
| x^4+3x^3+9x^2+27x+81 | 4 | 4, 4, 4, 4 | 4, 4, 4, 4 |
| x^6-5x^5+40x^3-320x+512 | 8 | 8, 8, 8, 8 | 8, 8, 8, 8 |

The change has been tested only on these examples, not against the test suite of Magma.

## Applying the patch

The patch is against the package sources of Magma 2.30-1 and is not needed to use this package. To try it
without touching the installation, copy the package tree, patch the copy and point Magma at it:

    cp -r <magma>/package /somewhere/package_patched
    cd /somewhere/package_patched && patch -p1 < <this folder>/subdir_product.patch
    MAGMA_SYSTEM_SPEC=/somewhere/package_patched/spec magma

With the patch, `galois_group_is_fixed` returns true and `pAdicEmbeddingsData` uses
`GaloisGroupConjugation` also for a reducible Weil polynomial.
