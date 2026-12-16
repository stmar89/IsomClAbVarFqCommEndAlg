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
// of Q inside) C. It is given by Magma's GaloisGroupConjugation, which matches the p-adic and the complex roots of h
// through an isomorphism of their splitting fields over Q.
// Through this identification, each complex embedding phi of E induces:
// - a place nu of E above p;
// - a slot j in Z/f_nu, where f_nu is the inertia degree of nu: fixing one embedding phi_nu inducing nu, the slot of
//   phi is the j such that the embedding of the residue field k_nu induced by phi is the one of phi_nu followed by
//   x:->x^(p^j).
// These data are used by the Shimura-Taniyama condition and by the computation of the local signs which decide
// whether a pair (delta,PHI) is admissible.

declare verbose pAdicEmbeddings,2;

declare attributes IsogenyClassFq : pAdicEmbeddingsData,
                                    pAdicEmbeddingsGaloisData; // <S,psi>: the p-adic Galois data of h and the
                                    // indices psi[k] of the root of h which is the image of the Frobenius
                                    // under the k-th complex embedding; see pAdicEmbeddingValues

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

/////////////////////////////////////////////////////
// pAdicEmbeddingsData
/////////////////////////////////////////////////////

intrinsic pAdicEmbeddingsData(isog::IsogenyClassFq) -> SeqEnum[AlgEtQIdl], SeqEnum[RngIntElt], SeqEnum[RngIntElt]
{Let E be the commutative endomorphism algebra of the isogeny class and homs:=HomsToC(E) its complex embeddings. Using an identification of an algebraic closure of Qp with C given by GaloisGroupConjugation, it returns:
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

        // 1. Galois data over Qp and over C, and the matching of the roots.
        // GaloisGroup accepts h also when it is reducible, and returns the Galois data as third output.
        // GaloisGroupConjugation(S,T) returns a permutation c such that the p-adic root rp[i] corresponds to the complex
        // root rc[i^c] (the direction was tested on examples with Galois splitting field: the relations rp[j]=g(rp[i]),
        // with g in Q[x], are respected by i:->i^c and not by i:->i^(c^-1)).
        _,_,S:=GaloisGroup(h : Type:="p-Adic", Prime:=p);
        _,_,T:=GaloisGroup(h : Type:="Complex");
        c:=GaloisGroupConjugation(S,T);
        vprint pAdicEmbeddings : "pAdicEmbeddingsData : Galois data and conjugation computed";

        // 2. The k-th complex embedding of E corresponds to the complex root closest to homs[k](F),
        // hence to the p-adic root with index psi[k].
        // As for the p-adic roots in 3. below, the complex roots stored in T can have a precision which is far too
        // low to tell them apart: precision 1 has been observed for x^6-5*x^5+40*x^3-320*x+512 over F_8. So we ask
        // for them with precision prec_C and double prec_C until every embedding is matched with a root which is
        // well separated from the others.
        homs:=HomsToC(E);
        prec_C:=Precision(Codomain(homs[1]));
        repeat
            rc:=[ GaloisRoot(i,T : Prec:=prec_C) : i in [1..n] ];
            CC:=Parent(rc[1]);
            psi:=[];
            ok:=true;
            for hh in homs do
                ds:=[ Abs(CC!hh(F)-r) : r in rc ];
                min,ind:=Min(ds);
                // the closest root must be well separated from the others
                if not forall{ d : d in Remove(ds,ind) | d gt 10^6*min } then
                    ok:=false;
                    break;
                end if;
                Append(~psi,ind^(c^-1));
            end for;
            ok:=ok and #Seqset(psi) eq n;
            if not ok then
                // the roots of h are distinct, so enough precision separates them. Above the precision of homs the
                // comparison cannot improve any more: then it is the precision of the default real field which is
                // too low (see HomsToC).
                assert prec_C lt 8*Precision(Codomain(homs[1]));
                prec_C*:=2;
                vprintf pAdicEmbeddings : "pAdicEmbeddingsData : complex precision increased to %o\n",prec_C;
            end if;
        until ok;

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

        // 3. and 4. Places and slots.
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
        // complex embedding, the index of the p-adic root which is the image of the Frobenius
        isog`pAdicEmbeddingsGaloisData:=<S,psi>;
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
