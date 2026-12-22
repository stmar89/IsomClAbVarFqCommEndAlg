/* vim: set syntax=magma : */

/////////////////////////////////////////////////////
// Stefano Marseglia, stefano.marseglia89@gmail.com
// https://stmar89.github.io/index.html
//
// Distributed under the terms of the GNU Lesser General Public License (L-GPL)
//      http://www.gnu.org/licenses/
//
// This program is free software; you can redistribute it and/or modify
// it under the terms of the GNU Lesser General Public License as published by
// the Free Software Foundation; either version 3.0 of the License, or
// (at your option) any later version.
//
// This program is distributed in the hope that it will be useful,
// but WITHOUT ANY WARRANTY; without even the implied warranty of
// MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE.  See the
// GNU Lesser General Public License for more details.
//
// You should have received a copy of the GNU Lesser General Public License
// along with this program; if not, write to the Free Software
// Foundation, Inc., 51 Franklin St, Fifth Floor, Boston, MA 02110-1301  USA
//
// Copyright 2026, S. Marseglia
/////////////////////////////////////////////////////

/////////////////////////////////////////////////////
// p-adic places and slots of the complex embeddings
/////////////////////////////////////////////////////
// Let E=Q[F] be the commutative endomorphism algebra of the isogeny class, with Weil polynomial h (squarefree), over
// Fq with q=p^a. We fix once and for all an identification of an algebraic closure of Qp with (an algebraic closure
// of Q inside) C. It is given by a matching of the p-adic and the complex roots of h which is induced by an
// isomorphism of their splitting fields over Q: by Magma's GaloisGroupConjugation, and by the local function
// consistent_matching when h is reducible and the installed Magma computes a wrong Galois group for a reducible
// polynomial (see the FIXME there).
// Through this identification, each complex embedding phi of E induces:
// - a place nu of E above p;
// - a slot j in Z/f_nu, where f_nu is the inertia degree of nu: fixing one embedding phi_nu inducing nu, the slot of
//   phi is the j such that the embedding of the residue field k_nu induced by phi is the one of phi_nu followed by
//   x:->x^(p^j).
// These data are used by the Shimura-Taniyama condition and by the computation of the local signs which decide
// whether a pair (delta,PHI) is admissible.

declare verbose pAdicEmbeddings,2;

declare attributes IsogenyClassFq : pAdicEmbeddingsData,
                                    pAdicEmbeddingsGaloisData; // <S,psi,G>: the p-adic Galois data of h, the
                                    // indices psi[k] of the root of h which is the image of the Frobenius
                                    // under the k-th complex embedding (see pAdicEmbeddingValues), and the
                                    // permutation group G returned by GaloisGroup together with S, acting on the
                                    // indices i of the roots GaloisRoot(i,S). For a reducible h the installed
                                    // Magma can return a group G larger than the Galois group (see the FIXME
                                    // below). In every example seen so far G contained the Galois group, which
                                    // is then the subgroup of the elements of G that are automorphisms: the
                                    // local function galois_data_K computes it by the theta test.

/////////////////////////////////////////////////////
// Local functions
/////////////////////////////////////////////////////

embedding_value:=function(E,z,r)
// The image of z in E under the embedding which sends the Frobenius F to the root r of the Weil polynomial,
// as an element of the field of fractions of the ring of r. We write z as a polynomial in F and evaluate it
// at r. A rational coefficient with p in the denominator does not coerce into the ring of the root, so we
// clear the denominator D, evaluate an integral polynomial, and divide by D in the field of fractions.
    F:=PrimitiveElement(E);
    n:=AbsoluteDimension(E);
    Mpow:=Matrix(Rationals(),[ AbsoluteCoordinates(F^i) : i in [0..n-1] ]);
    g:=Polynomial(Rationals(),Eltseq(Solution(Mpow,Vector(Rationals(),AbsoluteCoordinates(z)))));
    D:=LCM([ Denominator(cc) : cc in Coefficients(g) ]);
    return FieldOfFractions(Parent(r))!Evaluate(PolynomialRing(Integers())!(D*g),r) / D;
end function;

// FIXME (December 2026, Magma 2.30-1). The matching of the p-adic and the complex roots of h should be nothing
// but GaloisGroupConjugation(S,T), which is documented to return "a permutation of the roots of S that induces
// an isomorphism of the splitting fields". For a reducible h it can instead return, with no warning, a
// permutation which does not: the cause is that GaloisGroup itself returns a wrong group. For example, for the
// squarefree polynomial h=(x^2-2)*(x^2-8), whose splitting field Q(sqrt(2)) has degree 2, so that the Galois
// group acting on the four roots of h has order 2, Magma returns a group of order 4 both for Prime:=3 and for
// Type:="Complex", while for Prime:=5 it returns the correct group; the permutation returned for the pair
// (Prime:=3, Type:="Complex") is the identity, which matches sqrt(2) with sqrt(2) but 2*sqrt(2) with -2*sqrt(2),
// and GaloisGroupConjugation of the two p-adic runs fails with an assertion inside the Magma package. The same
// happens with h=(x^2+3)*(x^2+3*x+3), the Weil polynomial of an isogeny class of abelian surfaces over F_3, and
// there the wrong matching produces wrong local signs. See dev/magma_patch for the example reported to the
// Magma group, and for the cause and a one line patch.
// Until this is fixed, the matching is computed by consistent_matching below whenever h is reducible and the
// installed Magma has the bug, which is tested by galois_group_is_fixed: so nothing has to be changed here
// when a corrected version of Magma is installed. For an irreducible h, where the bug does not occur,
// GaloisGroupConjugation is always used: consistent_matching needs the splitting field of h, which is small
// when the factors of h are small but can have degree 2^g*g!.
// TO RESTORE THE ORIGINAL CODE when every supported version of Magma has the bug fixed: delete tower_value,
// consistent_matching and galois_group_is_fixed, and in pAdicEmbeddingsData keep only the first branch of the
// matching, that is, replace
//      if IsIrreducible(h) or galois_group_is_fixed() then ... else ... end if;
// by the two lines
//      c:=GaloisGroupConjugation(S,T);
//      m:=[ i^(c^-1) : i in [1..n] ];
// The group G stored in pAdicEmbeddingsGaloisData comes from the same call to GaloisGroup, so it can be too large
// as well. The local function galois_data_K (at the end of this file) removes the permutations of G which are not
// automorphisms by the theta test; once the bug is fixed the test keeps the whole of G, so it can stay as it is.

galois_group_is_fixed:=function()
// Whether the installed Magma computes the Galois group of a reducible polynomial correctly: see the FIXME
// above. The splitting field of the test polynomial (x^2-2)*(x^2-8) is Q(sqrt(2)), so its Galois group, acting
// on the four roots, has order 2; the two runs are the two which are affected, the complex one and a p-adic
// one at a prime dividing the discriminant. The test takes about a tenth of a second.
    x:=PolynomialRing(Integers()).1;
    f:=(x^2-2)*(x^2-8);
    return #GaloisGroup(f : Type:="Complex") eq 2 and #GaloisGroup(f : Prime:=3) eq 2;
end function;

tower_value:=function(x,imgs,R)
// The image of x, an element of a tower of number fields over Q, in the ring R, where imgs contains the images
// of the generators of the tower, the one of the top field first; so #imgs is the height of the tower and the
// element at the bottom of the recursion is a rational number.
    if #imgs eq 0 then
        return R!(Rationals()!x);
    end if;
    cs:=Eltseq(x); // the coordinates of x over the field below
    v:=R!0;
    for i:=#cs to 1 by -1 do // Horner
        v:=v*imgs[1]+$$(cs[i],imgs[[2..#imgs]],R);
    end for;
    return v;
end function;

consistent_matching:=function(h,rc,rp)
// Given the complex roots rc and the p-adic roots rp of the squarefree polynomial h, both in any order, it
// returns a sequence m such that the matching rc[i] :-> rp[m[i]] is induced by an isomorphism of the splitting
// fields of h over Q, together with true. It returns false if the precision of the roots is not enough to
// decide: the caller should then increase it and call again.
// The roots are matched one at a time. K is the number field generated by the roots which have been matched so
// far, as a tower of number fields over Q, given together with the images imgs_C and imgs_P of the generators
// of the tower in C and in the field of fractions Om of the ring of the p-adic roots; that is, K is given with
// an isomorphism onto a subfield of C and one onto a subfield of Om, which agree on the matched roots. The next
// complex root rc[i] is a root of exactly one irreducible factor g of h over K, read in C through imgs_C; its
// image under the isomorphism is then a root of g read in Om through imgs_P. Any of those roots can be taken,
// since every choice extends the isomorphism to K adjoined rc[i], and the extended isomorphism is used for the
// roots which are matched later. At the end K contains all the roots of h, so it is a splitting field of h.
    n:=Degree(h);
    CC:=Parent(rc[1]);
    Om:=FieldOfFractions(Parent(rp[1]));
    K:=Rationals();
    imgs_C:=[CC|];
    imgs_P:=[Om|];
    m:=[ 0 : i in [1..n] ];
    facs:=[];
    new_K:=true; // whether h has to be factored again over K
    for i in [1..n] do
        if new_K then
            facs:=[ ff[1] : ff in Factorization(PolynomialRing(K)!h) ];
            new_K:=false;
        end if;
        // the factor of h over K which has rc[i] as a root, read in C
        vals:=[ Abs(Evaluate(Polynomial([ CC | tower_value(cf,imgs_C,CC) : cf in Coefficients(ff) ]),rc[i]))
                                                                                            : ff in facs ];
        min,ig:=Min(vals);
        // rc[i] must be clearly a root of one factor only
        if not forall{ v : v in Remove(vals,ig) | v gt 10^6*min } then
            return m,false;
        end if;
        g:=facs[ig];
        // the roots of the same factor, read in Om, among the p-adic roots which are still free
        gP:=Polynomial([ Om | tower_value(cf,imgs_P,Om) : cf in Coefficients(g) ]);
        cands:=[ j : j in [1..n] | not j in m and IsWeaklyZero(Evaluate(gP,Om!rp[j])) ];
        // the roots of h which have already been matched are roots of linear factors of h over K, hence not of
        // g if g is not linear: so the free roots of g are exactly Degree(g) many, unless the precision of the
        // p-adic roots is too low to tell the roots of g from the others
        if #cands ne Degree(g) then
            return m,false;
        end if;
        m[i]:=cands[1];
        if Degree(g) gt 1 then
            // the isomorphism is extended to K adjoined the two matched roots
            K:=NumberField(g);
            imgs_C:=[CC| rc[i] ] cat imgs_C;
            imgs_P:=[Om| rp[cands[1]] ] cat imgs_P;
            new_K:=true;
        end if;
    end for;
    return m,true;
end function;

/////////////////////////////////////////////////////
// pAdicEmbeddingsData
/////////////////////////////////////////////////////

intrinsic pAdicEmbeddingsData(isog::IsogenyClassFq) -> SeqEnum[AlgEtQIdl], SeqEnum[RngIntElt], SeqEnum[RngIntElt]
{Let E be the commutative endomorphism algebra of the isogeny class and homs:=HomsToC(E) its complex embeddings. Using an identification of an algebraic closure of Qp with C given by a matching of the p-adic and the complex roots of the Weil polynomial induced by an isomorphism of their splitting fields, it returns:
- the sequence nus of the places of E above p, in the order pl0 cat pl01 cat pl1 of PlacesOfQFAbove_p;
- a sequence place such that homs[k] induces the place nus[place[k]];
- a sequence slot such that homs[k] lies in the slot slot[k] in [0..f-1], where f is the inertia degree of nus[place[k]]. The slot 0 contains the first embedding of homs which induces the place.
The output is stored in an attribute of the isogeny class: the identification is chosen only once.}
    if not assigned isog`pAdicEmbeddingsData then
        vprint pAdicEmbeddings : "pAdicEmbeddingsData : start";
        h:=PolynomialRing(Integers())!WeilPolynomial(isog);
        n:=Degree(h);
        p:=CharacteristicFiniteField(isog);
        E:=Algebra(ZFVOrder(isog));
        F:=PrimitiveElement(E); // the Frobenius
        assert MinimalPolynomial(F) eq h;

        // 1. Galois data over Qp and over C.
        // GaloisGroup accepts h also when it is reducible, and returns the Galois data as third output. The group
        // G is stored as well: it must come from the same call as S, since another call can number the roots in
        // another way.
        G,_,S:=GaloisGroup(h : Type:="p-Adic", Prime:=p);
        _,_,T:=GaloisGroup(h : Type:="Complex");
        vprint pAdicEmbeddings : "pAdicEmbeddingsData : Galois data computed";

        // 2. The k-th complex embedding of E corresponds to the complex root closest to homs[k](F): ind_c[k] is
        // the index of that root.
        // As for the p-adic roots in 4. below, the complex roots stored in T can have a precision which is far too
        // low to tell them apart: precision 1 has been observed for x^6-5*x^5+40*x^3-320*x+512 over F_8. So we ask
        // for them with precision prec_C and double prec_C until every embedding is matched with a root which is
        // well separated from the others.
        homs:=HomsToC(E);
        prec_C:=Precision(Codomain(homs[1]));
        repeat
            rc:=[ GaloisRoot(i,T : Prec:=prec_C) : i in [1..n] ];
            CC:=Parent(rc[1]);
            ind_c:=[];
            ok:=true;
            for hh in homs do
                ds:=[ Abs(CC!hh(F)-r) : r in rc ];
                min,ind:=Min(ds);
                // the closest root must be well separated from the others
                if not forall{ d : d in Remove(ds,ind) | d gt 10^6*min } then
                    ok:=false;
                    break;
                end if;
                Append(~ind_c,ind);
            end for;
            ok:=ok and #Seqset(ind_c) eq n;
            if not ok then
                // the roots of h are distinct, so enough precision separates them. Above the precision of homs the
                // comparison cannot improve any more: then it is the precision of the default real field which is
                // too low (see HomsToC).
                assert prec_C lt 8*Precision(Codomain(homs[1]));
                prec_C*:=2;
                vprintf pAdicEmbeddings : "pAdicEmbeddingsData : complex precision increased to %o\n",prec_C;
            end if;
        until ok;

        // 3. The matching of the complex and the p-adic roots: the complex root rc[i] corresponds to the p-adic
        // root rp[m[i]], so that the k-th complex embedding of E corresponds to the p-adic root with index psi[k].
        // The second branch is the workaround for the bug of GaloisGroup on reducible input: see the FIXME above
        // consistent_matching.
        if IsIrreducible(h) or galois_group_is_fixed() then
            // GaloisGroupConjugation(S,T) returns a permutation c such that the p-adic root rp[i] corresponds to the
            // complex root rc[i^c] (the direction was tested on examples with Galois splitting field: the relations
            // rp[j]=g(rp[i]), with g in Q[x], are respected by i:->i^c and not by i:->i^(c^-1)).
            c:=GaloisGroupConjugation(S,T);
            m:=[ i^(c^-1) : i in [1..n] ];
            vprint pAdicEmbeddings : "pAdicEmbeddingsData : roots matched by GaloisGroupConjugation";
        else
            vprint pAdicEmbeddings : "pAdicEmbeddingsData : roots matched by consistent_matching (the installed Magma computes a wrong Galois group for a reducible polynomial)";
            // the roots are asked for with increasing precision until the matching is determined; the index of a
            // root does not depend on the precision, so the matching ind_c of 2. stays valid
            prec_p:=20;
            repeat
                rc:=[ GaloisRoot(i,T : Prec:=prec_C) : i in [1..n] ];
                rp:=[ GaloisRoot(i,S : Prec:=prec_p) : i in [1..n] ];
                m,ok:=consistent_matching(h,rc,rp);
                if not ok then
                    assert prec_p le 2^14;
                    prec_p*:=2;
                    prec_C*:=2;
                    vprintf pAdicEmbeddings : "pAdicEmbeddingsData : precisions increased to %o and %o in the matching of the roots\n",prec_p,prec_C;
                end if;
            until ok;
        end if;
        psi:=[ m[ind_c[k]] : k in [1..n] ];
        assert #Seqset(psi) eq n;
        vprint pAdicEmbeddings : "pAdicEmbeddingsData : roots matched";

        // Coordinates of elements of E in the power basis 1,F,...,F^(n-1).
        Mpow:=Matrix(Rationals(),[ AbsoluteCoordinates(F^i) : i in [0..n-1] ]);
        as_pol:=function(z)
            return Polynomial(Rationals(),Eltseq(Solution(Mpow,Vector(Rationals(),AbsoluteCoordinates(z)))));
        end function;
        // ev(z,k,rp) is the image of z under the k-th embedding, as an element of the field of fractions of the ring of
        // the p-adic roots rp. A rational coefficient with p in the denominator does not coerce into the ring of the
        // roots: we clear the denominator D, evaluate an integral polynomial, and divide by D in the field of fractions.
        // NB: rp is an argument, since a Magma function sees the values of the outer variables at its definition.
        ev:=function(z,k,rp)
            g:=as_pol(z);
            D:=LCM([ Denominator(cc) : cc in Coefficients(g) ]);
            r:=rp[psi[k]];
            return FieldOfFractions(Parent(r))!Evaluate(PolynomialRing(Integers())!(D*g),r) / D;
        end function;

        // 4. and 5. Places and slots.
        pl0,pl01,pl1:=PlacesOfQFAbove_p(isog);
        nus:=pl0 cat pl01 cat pl1;
        tnus:=UniformizersInQFAt_p(isog,nus); // tnus[i] is a uniformizer at nus[i] and a unit at the other places above p
        // The roots stored in S can have precision 0 (it happens when h is reducible): we ask for them with precision
        // prec, measured in the uniformizer of the ring of the roots, and double prec until all the valuations and
        // residues that we use are determined.
        prec:=20;
        repeat
            rp:=[ GaloisRoot(i,S : Prec:=prec) : i in [1..n] ];
            ok:=true;
            // places: homs[k] induces nus[i] iff its value at tnus[i] has positive valuation
            place:=[];
            for k in [1..n] do
                vals:=[ ev(t,k,rp) : t in tnus ];
                // a valuation is determined if the absolute precision is larger than the valuation
                if not forall{ v : v in vals | not IsWeaklyZero(v) and AbsolutePrecision(v) gt Valuation(v) } then
                    ok:=false;
                    break;
                end if;
                pos:=[ i : i in [1..#nus] | Valuation(vals[i]) gt 0 ];
                assert #pos eq 1;
                Append(~place,pos[1]);
            end for;
            if ok then
                R:=IntegerRing(Parent(rp[1]));
                _,red:=ResidueClassField(R);
                slot:=[ -1 : k in [1..n] ];
                for i->nu in nus do
                    Sig:=[ k : k in [1..n] | place[k] eq i ]; // the embeddings inducing nu
                    f:=Ilog(p,#ResidueField(nu));
                    e:=RamificationIndex(nu);
                    assert #Sig eq e*f;
                    // gam is integral and its residue generates k_nu, so the residue of its image under an embedding
                    // determines the induced embedding of k_nu
                    gam:=PrimitiveElementResidueField(nu);
                    vals:=[ ev(gam,k,rp) : k in Sig ];
                    if not forall{ v : v in vals | AbsolutePrecision(v) gt 0 } then
                        ok:=false;
                        break;
                    end if;
                    vals:=[ red(R!v) : v in vals ];
                    for ik->k in Sig do
                        js:=[ j : j in [0..f-1] | vals[ik] eq vals[1]^(p^j) ];
                        assert #js eq 1;
                        slot[k]:=js[1];
                    end for;
                    // each slot contains e embeddings
                    assert forall{ j : j in [0..f-1] | #[ k : k in Sig | slot[k] eq j ] eq e };
                end for;
            end if;
            if not ok then
                prec*:=2;
                vprintf pAdicEmbeddings : "pAdicEmbeddingsData : p-adic precision increased to %o\n",prec;
            end if;
        until ok;

        // Sanity checks on the complex conjugation (delta-note, Section 5.1 and Step 2):
        // - bar(phi) induces bar(nu);
        // - if nu=bar(nu), the conjugation preserves the slots if nu is ramified over E^+, and shifts them by f_nu/2 if nu
        //   is inert over E^+. In the first case rho_nu=id, in the second case rho_nu=id iff g_nu divides f_nu/2, where
        //   g_nu=gcd(f_nu,a) is the number of places of the Dieudonne algebra above nu.
        if GetAssertions() ge 1 then
            ind_conj:=[ Index([ Abs(ComplexConjugate(hh(F))-hh2(F)) lt 10^(-Precision(Codomain(hh)) div 2) : hh2 in homs ],
                                                                                                    true) : hh in homs ];
            assert forall{ k : k in [1..n] | ind_conj[k] ne 0 and nus[place[ind_conj[k]]] eq ComplexConjugate(nus[place[k]]) };
            for i->nu in nus do
                if ComplexConjugate(nu) eq nu then
                    f:=Ilog(p,#ResidueField(nu));
                    shifts:={ (slot[ind_conj[k]]-slot[k]) mod f : k in [1..n] | place[k] eq i };
                    assert #shifts eq 1 and (2*Rep(shifts)) mod f eq 0;
                    if GetAssertions() ge 2 then
                        a:=Ilog(p,FiniteField(isog));
                        PPs:=PlacesOfDieudonneAlgebraAbovePlaceOfQF(isog,nu);
                        rho_id:=BarOnIdeal(isog,PPs[1]) eq PPs[1];
                        assert2 rho_id eq ( Rep(shifts) eq 0 or ((f div 2) mod Gcd(f,a)) eq 0 );
                    end if;
                end if;
            end for;
        end if;
        isog`pAdicEmbeddingsData:=<nus,place,slot>;
        // the data of the identification, for pAdicEmbeddingValues: the p-adic Galois data and, for every
        // complex embedding, the index of the p-adic root which is the image of the Frobenius; and the group G
        isog`pAdicEmbeddingsGaloisData:=<S,psi,G>;
        vprint pAdicEmbeddings : "pAdicEmbeddingsData : end";
    end if;
    return Explode(isog`pAdicEmbeddingsData);
end intrinsic;

/////////////////////////////////////////////////////
// Values of the p-adic embeddings
/////////////////////////////////////////////////////

intrinsic pAdicEmbeddingValues(isog::IsogenyClassFq, z::AlgEtQElt, prec::RngIntElt) -> SeqEnum
{Given an element z of the commutative endomorphism algebra E of the isogeny class and a precision prec, returns the sequence of the images of z under the p-adic embeddings of E, computed with precision prec in the uniformizer of the ring of the p-adic roots of the Weil polynomial. The k-th image is the one of the embedding which corresponds to HomsToC(E)[k] under the identification of an algebraic closure of Qp with C fixed by pAdicEmbeddingsData, so that it induces the place and the slot given by that intrinsic. The images lie in the field of fractions of the ring of the roots, and can be zero divisors only if z is.}
    _:=pAdicEmbeddingsData(isog); // fixes the identification, if it has not been fixed yet
    S:=isog`pAdicEmbeddingsGaloisData[1];
    psi:=isog`pAdicEmbeddingsGaloisData[2];
    E:=Algebra(ZFVOrder(isog));
    require Parent(z) cmpeq E : "the element must belong to the commutative endomorphism algebra of the isogeny class";
    require prec gt 0 : "the precision must be positive";
    rp:=[ GaloisRoot(i,S : Prec:=prec) : i in [1..#psi] ];
    return [ embedding_value(E,z,rp[psi[k]]) : k in [1..#psi] ];
end intrinsic;

/////////////////////////////////////////////////////
// Index of an embedding
/////////////////////////////////////////////////////

intrinsic IndexOfHomToC(isog::IsogenyClassFq, hh::Map) -> RngIntElt
{Given a complex embedding hh of the commutative endomorphism algebra E of the isogeny class, for example one in Homs(PHI) for a CM-type PHI, returns the index k such that hh coincides with HomsToC(E)[k]. The embeddings are compared through their values at the Frobenius.}
    E:=Algebra(ZFVOrder(isog));
    F:=PrimitiveElement(E);
    homs:=HomsToC(E);
    prec:=Min(Precision(Codomain(hh)),Precision(Codomain(homs[1])));
    CC:=ComplexField(prec);
    ds:=[ Abs(CC!hh(F)-CC!h2(F)) : h2 in homs ];
    min,k:=Min(ds);
    assert min lt 10^(-prec div 2) and forall{ d : d in Remove(ds,k) | d gt 10^(-prec div 2) };
    return k;
end intrinsic;

/////////////////////////////////////////////////////
// Shimura-Taniyama condition
/////////////////////////////////////////////////////

intrinsic IsShimuraTaniyama(isog::IsogenyClassFq, PHI::AlgEtQCMType) -> BoolElt
{Returns whether the CM-type PHI satisfies the Shimura-Taniyama condition with respect to the identification of an algebraic closure of Qp with C fixed by pAdicEmbeddingsData: for every place nu of E above p, the number of embeddings in PHI inducing nu equals s(nu)*n_nu, where s(nu) is the slope of nu and n_nu is the number of embeddings inducing nu.
Note that changing the identification acts on the set of CM-types satisfying the condition by an element of the Galois group of the splitting field of the Weil polynomial.}
    nus,place,_:=pAdicEmbeddingsData(isog);
    ks:=[ IndexOfHomToC(isog,hh) : hh in Homs(PHI) ];
    return forall{ i : i in [1..#nus] | #[ k : k in ks | place[k] eq i ] eq Slope(nus[i])*#[ k : k in [1..#place] | place[k] eq i ] };
end intrinsic;

/////////////////////////////////////////////////////
// Slot counts
/////////////////////////////////////////////////////

intrinsic SlotCounts(isog::IsogenyClassFq, PHI::AlgEtQCMType, nu::AlgEtQIdl) -> SeqEnum[RngIntElt]
{Given a CM-type PHI and a place nu of E above p, returns the sequence [|PHI|_0,...,|PHI|_(f-1)], where f is the inertia degree of nu and |PHI|_j is the number of embeddings of PHI inducing nu which lie in the slot j (see pAdicEmbeddingsData).}
    nus,place,slot:=pAdicEmbeddingsData(isog);
    i:=Index(nus,nu);
    require i ne 0 : "nu must be a place of the commutative endomorphism algebra above p";
    f:=Ilog(CharacteristicFiniteField(isog),#ResidueField(nu));
    ks:=[ IndexOfHomToC(isog,hh) : hh in Homs(PHI) ];
    return [ #[ k : k in ks | place[k] eq i and slot[k] eq j ] : j in [0..f-1] ];
end intrinsic;

/////////////////////////////////////////////////////
// The Galois group of the field of the p-adic roots
/////////////////////////////////////////////////////
// Used by the local sign at a ramified place (LocalSigns.m). Let K be the field of the p-adic roots r_1,...,r_n of
// h stored in pAdicEmbeddingsGaloisData, that is, the splitting field of h over Qp, with ramification index e_K,
// inertia degree f_K and maximal unramified subfield K^ur. For g in its Galois group G_K, the automorphism s_g of
// K maps r_i to r_(i^g). The local sign needs G_K, the Frobenius exponent of each s_g on K^ur, and s_g applied to
// elements of K which are not roots.
// - Applying s_g. Fix a primitive linear form theta=sum c_i*r_i. An element y of K is written as a polynomial
//   P_y(theta) with coefficients in Qp, and then s_g(y)=P_y(s_g(theta)) with s_g(theta)=sum c_i*r_(i^g). The
//   coordinates of P_y are computed exactly: the integral coordinates of y and of the powers of theta over Qp are
//   truncated to integers, and the linear system is solved over Q. This is correct as long as the precision is
//   large compared with the denominators, which the test below checks.
// - The group. The group G stored by pAdicEmbeddingsData can be larger than G_K when h is reducible (the FIXME
//   above). Its elements that are automorphisms are found by the theta test: g is an automorphism if and only if
//   r_(i^g)=P_(r_i)(s_g(theta)) for every i. Numerically, G_K is the set of the [K:Qp] elements of G with the
//   largest values of min_i v(r_(i^g)-P_(r_i)(s_g(theta))), which must be separated from the values of the other
//   elements by a clear gap. On the 91 classes over F_2 tested, G was larger than G_K in 84 of them.
// - The Frobenius exponents. If zeta is a lift of a generator of the residue field k_K of K, then s_g restricts to
//   sigma_hat^j on K^ur, where sigma_hat=tau^-1 is the geometric Frobenius, for the unique j modulo f_K with
//   red(s_g(zeta))^(p^j)=red(zeta). The inertia group I_K consists of the g with j=0.

flat:=function(y)
// The coordinates of the element y of a tower of p-adic fields over the prime field Qp.
    if Parent(y) cmpeq PrimeField(Parent(y)) then
        return [y];
    end if;
    return &cat[ $$(z) : z in Eltseq(y) ];
end function;

to_Z:=function(y)
// The coordinates of flat(y), for an integral element y of a tower of p-adic fields, as integers: each one is
// truncated to its precision.
    Zp:=RingOfIntegers(PrimeField(Parent(y)));
    return [ Integers()!(Zp!c) : c in flat(y) ];
end function;

as_poly_in_theta:=function(K,M,y)
// The coefficients of the polynomial P_y with y=P_y(theta), where y is an integral element of the p-adic field K and
// M is the matrix whose rows are to_Z(theta^k) for k in [0..[K:Qp]-1], as returned by galois_data_K. See the
// comments above.
    return [ K!c : c in Eltseq(Solution(M,Vector(Rationals(),to_Z(y)))) ];
end function;

eval_poly_in_theta:=function(P,t)
// The value P(t) of the polynomial with coefficients P at t, with P[1] the constant term.
    return &+[ P[k]*t^(k-1) : k in [1..#P] ];
end function;

galois_data_K:=function(isog,prec)
// Computes the Galois data of the field K of the p-adic roots of the Weil polynomial, taken at precision prec, as
// explained above. Returns ok, which is false if the precision is not enough to determine them, and the tuple
//      <K,r,M,GK,sthK,jg,IK,tol>
// where:
// - r is the sequence of the roots, in K, numbered as the GaloisData S stored by pAdicEmbeddingsData;
// - M is the matrix of as_poly_in_theta;
// - GK is the sequence of the elements of G_K, as permutations of the indices of r, and sthK[l]=s_g(theta) for
//   g=GK[l];
// - jg[l] in [0..f_K-1] is the Frobenius exponent of GK[l], and IK is the sequence of the indices l of the elements
//   of the inertia group;
// - tol is half of the smallest value of the theta test kept in G_K: two elements of K whose difference has
//   valuation at least tol plus the valuation of one of them are regarded as equal.
// The checks which can fail because the precision is too small make the function return false: the rank of the
// system for the coordinates in theta, the gap of the theta test, and the residues of the s_g(zeta).
// The linear form theta is chosen deterministically: the first c>=2 such that theta=sum c^(i-1)*r_i is
// primitive. Any primitive theta gives the same G_K and the same automorphisms s_g.
    _:=pAdicEmbeddingsData(isog); // fixes the identification, if it has not been fixed yet
    S,psi,G:=Explode(isog`pAdicEmbeddingsGaloisData);
    p:=CharacteristicFiniteField(isog);
    E:=Algebra(ZFVOrder(isog));
    F:=PrimitiveElement(E);
    n:=AbsoluteDimension(E);
    r:=[ GaloisRoot(i,S : Prec:=prec) : i in [1..n] ];
    K:=FieldOfFractions(Parent(r[1]));
    r:=[ K!y : y in r ];
    // the roots are the ones of pAdicEmbeddingValues: phi_k(F)=r_(psi(k))
    Fvals:=[ K!y : y in pAdicEmbeddingValues(isog,F,prec) ];
    assert forall{ k : k in [1..n] | IsWeaklyZero(Fvals[k]-r[psi[k]]) };
    deg:=AbsoluteDegree(K);
    fK:=AbsoluteInertiaDegree(K);
    eK:=deg div fK;
    OK:=RingOfIntegers(K);
    kK,redK:=ResidueClassField(OK);
    lin:=func< cs, rr | &+[ cs[i]*rr[i] : i in [1..n] ] >;
    act:=func< g, rr | [ rr[i^g] : i in [1..n] ] >;

    // theta: the rank of the truncated system can be too small only if theta is not primitive or if the precision
    // is too small, so a few values of c are tried before concluding that the precision is too small
    found:=false;
    for c in [2..2+2*n] do
        cth:=[ c^(i-1) : i in [1..n] ];
        theta:=lin(cth,r);
        M:=Matrix(Rationals(),[ to_Z(theta^k) : k in [0..deg-1] ]);
        if Rank(M) eq deg then
            found:=true;
            break;
        end if;
    end for;
    if not found then
        return false,<>;
    end if;

    // the theta test on every element of G
    Pr:=[ as_poly_in_theta(K,M,y) : y in r ];
    Gl:=[ g : g in G ];
    sth:=[ lin(cth,act(g,r)) : g in Gl ]; // s_g(theta)
    gv:=[ Min([ Valuation(eval_poly_in_theta(Pr[i],sth[l])-r[i^Gl[l]]) : i in [1..n] ]) : l in [1..#Gl] ];
    sv:=Reverse(Sort(gv));
    keep:=[ l : l in [1..#Gl] | gv[l] ge sv[deg] ];
    // the deg largest values must be separated from the others by a clear gap
    if #keep ne deg or not (#sv eq deg or sv[deg] gt 2*sv[deg+1]) then
        return false,<>;
    end if;
    GK:=[ Gl[l] : l in keep ];
    sthK:=[ sth[l] : l in keep ];
    assert Id(G) in GK and forall{ <x,y> : x,y in GK | x*y in GK };
    tol:=sv[deg] div 2;

    // the Frobenius exponents: s_g=sigma_hat^j on K^ur iff red(s_g(zeta))^(p^j)=red(zeta). The value of P_zeta
    // at s_g(theta) is only known up to the error of the coordinates of P_zeta, so at a low precision its residue
    // can be undetermined or wrong: then the precision is reported as too small.
    zeta:=K!(PrimitiveElement(kK) @@ redK);
    Pz:=as_poly_in_theta(K,M,zeta);
    z0:=redK(OK!zeta);
    jg:=[];
    for l in [1..deg] do
        sz:=eval_poly_in_theta(Pz,sthK[l]); // s_g(zeta)
        if Valuation(sz) ne 0 or AbsolutePrecision(sz) lt 1 then
            return false,<>;
        end if;
        zl:=redK(OK!sz);
        js:=[ j : j in [0..fK-1] | zl^(p^j) eq z0 ];
        if #js ne 1 then
            return false,<>;
        end if;
        Append(~jg,js[1]);
    end for;
    IK:=[ l : l in [1..deg] | jg[l] eq 0 ]; // the inertia group
    if #IK ne eK then
        return false,<>;
    end if;
    return true,<K,r,M,GK,sthK,jg,IK,tol>;
end function;

/* TESTS

    printf "### Testing pAdicEmbeddingsData, pAdicEmbeddingValues, IsShimuraTaniyama and SlotCounts:";
    //AttachSpec("depends.spec"); AttachSpec("spec");
    SetAssertions(2);
    PP<x>:=PolynomialRing(Integers());
    // x^4+3*x^2+9 : irreducible, one place above 3, inert over E^+;
    // x^4+3*x^3+6*x^2+9*x+9 = (x^2+3)*(x^2+3*x+3) : reducible, two ramified places; it is also the example
    //   on which Magma's GaloisGroup is wrong, so it exercises consistent_matching;
    // x^4+2*x^3+4*x^2+4*x+4 = (x^2+2)*(x^2+2*x+2) over F_2 : the two factors generate different quadratic
    //   fields, which is the height two tower of consistent_matching.
    for h in [ x^4+3*x^2+9, x^4+3*x^3+6*x^2+9*x+9, x^4+2*x^3+4*x^2+4*x+4 ] do
        isog:=IsogenyClass(h);
        E:=DeligneAlgebra(isog);
        n:=AbsoluteDimension(E);
        nus,place,slot:=pAdicEmbeddingsData(isog);
        assert #place eq n and #slot eq n;
        for i in [1..#nus] do
            // the embeddings inducing nu are e_nu*f_nu, equally distributed among the f_nu slots
            ks:=[ k : k in [1..n] | place[k] eq i ];
            assert #ks eq RamificationIndex(nus[i])*InertiaDegree(nus[i]);
            assert forall{ j : j in [0..InertiaDegree(nus[i])-1] |
                           #[ k : k in ks | slot[k] eq j ] eq RamificationIndex(nus[i]) };
        end for;
        // the index k is the one of HomsToC
        assert forall{ k : k in [1..n] | IndexOfHomToC(isog,HomsToC(E)[k]) eq k };
        // the images of the Frobenius are roots of the Weil polynomial
        vals:=pAdicEmbeddingValues(isog,PrimitiveElement(E),30);
        assert forall{ v : v in vals | IsWeaklyZero(Evaluate(PolynomialRing(Parent(v))!h,v)) };
        // the stored group G acts on the n roots, and its order is a multiple of the degree of the field of the
        // roots, as it is when G contains the Galois group
        G:=isog`pAdicEmbeddingsGaloisData[3];
        assert Degree(G) eq n and #G mod AbsoluteDegree(Parent(vals[1])) eq 0;
        // a uniformizer at nu has positive valuation exactly at the embeddings which induce nu
        for i in [1..#nus] do
            tv:=pAdicEmbeddingValues(isog,UniformizersInQFAt_p(isog,[nus[i]])[1],30);
            assert forall{ k : k in [1..n] | (Valuation(tv[k]) gt 0) eq (place[k] eq i) };
        end for;
        // the Shimura-Taniyama condition holds for at least one CM-type, and the slot counts of PHI at nu
        // add up to the number of embeddings of PHI which induce nu
        for PHI in AllCMTypes(isog) do
            ks:=[ IndexOfHomToC(isog,hh) : hh in Homs(PHI) ];
            assert forall{ i : i in [1..#nus] |
                           &+SlotCounts(isog,PHI,nus[i]) eq #[ k : k in ks | place[k] eq i ] };
        end for;
        assert exists{ PHI : PHI in AllCMTypes(isog) | IsShimuraTaniyama(isog,PHI) };
        printf ".";
    end for;
    SetAssertions(1);
    printf " all good!";
*/
