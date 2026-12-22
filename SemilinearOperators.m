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
// Copyright 2024, S. Marseglia
/////////////////////////////////////////////////////

declare verbose AlphaWTypeAtPlace,3;
declare verbose AlphaDualAtNonConjStablePlace,3;
declare verbose AlphaDualAtConjStablePlaceRhoId,3;

declare attributes IsogenyClassFq : AlphaWType,
                                    AlphaDualAtNonConjStablePlace,
                                    AlphaDualAtConjStablePlaceRhoId,
                                    AlphaDualAtConjStablePlaceRhoNotId,
                                    SemilinearOperatorsWType,
                                    SemilinearOperatorsDualComp,
                                    delta_inv;

integral_approx:=function(a,b,m,nus)
// Input: nus a list of places of the maximal order O of an étale algebra.
//        a,b in O, such that a/b is in O_nu, for every nu in nus.
//        m a positive integer.
// Output: an element y of O such that val_nu(y-a/b)>=m, for every nu in nus. 
    x:=a/b;
    O:=Order(nus[1]);
    if x in O then
        return x;
    end if;
    assert forall{nu:nu in nus|Valuation(a,nu) ge Valuation(b,nu)};
    bO:=b*O;
    fac_bO:=AssociativeArray(:Default:=0);
    for g in Factorization(bO) do
        fac_bO[g[1]]:=g[2];
    end for;
    
    ys:=[];
    for nu in nus do
        Enu,mnu:=Completion(nu: MinPrecision:=m+fac_bO[nu]);
        Append(~ys,(a@mnu/b@mnu)@@mnu);
    end for;
    assert forall{y:y in ys|y in O};
    if #nus eq 1 then
        y:=ys[1];
    else
        y:=CRT([nu^(m+fac_bO[nu]):nu in nus],ys);
    end if;
// OLD
//    fac_bO:=Factorization(bO);
//    supp_b:={ g[1]:g in fac_bO };
//    primes:=Setseq(supp_b join Seqset(nus));
//    cs:=[primes[i] in nus select One(O) else b:i in [1..#primes]];
//    c:=CRT([mu^m:mu in primes],cs);
//    y:=c*a/b; // y has positive valuation at every max ideal, hence it is integral
                // but I am not sure that it is congruent to a/b at nus ...
                // I should not merely put One(O), but actually compute b^-1 mod nu^(m+val_nu(b))
    assert y in O;
    assert2 forall{nu:nu in nus|Valuation(y,nu) eq Valuation(x,nu)};
    return y;
end function;

///////////////////////////////////////////////////////////////////////////////
///////////////////////////Alpha of W-type/////////////////////////////////////
///////////////////////////////////////////////////////////////////////////////

intrinsic AlphaWTypeAtPlace(isog::IsogenyClassFq,nu::AlgEtQIdl,m::RngIntElt)->AlgEtQElt,AlgEtQIdl
{Given an isogeny class isog, a place nu of the DeligneAlgebra and a positive integer m, returns an integral element alpha of the DieudonneAlgebra A whose image in the quotient (OA/p^mOA)_nu is congruent to the nu-component alpha_nu of an element of of W-type, that is, such that alpha'_nu=(1,....,1,u) where N_(LE_nu/E_nu)(u)=pi_nu. Moreover, it returns also the product of maximal ideals of A above nu, raised to the power m'*e where e is the common ramification index and m'>=m is the precision at which alpha was computed: an element computed by a previous call with a larger precision is returned.}
    if not assigned isog`AlphaWType then
        isog`AlphaWType:=AssociativeArray();
    end if;
    nu_Hash:=myHash(nu);
    // The cache stores <m,alpha_nu,PPs_nu_m_prod>, where m is the precision of the computation. A request at a
    // larger precision recomputes alpha_nu, a request at a smaller one returns the stored alpha_nu, which is
    // correct also modulo the smaller power of the places. The recomputed alpha_nu can differ from the stored
    // one, since the preimages taken below are not unique. This is harmless: the only caller,
    // SemilinearOperatorsWType, is computed once for each isogeny class.
    if not IsDefined(isog`AlphaWType,nu_Hash) or isog`AlphaWType[nu_Hash][1] lt m then
        _,_,_,_,A,pi_A,_,Delta_map:=DieudonneAlgebraCommEndAlg(isog);
        p:=CharacteristicFiniteField(isog);
        a:=Ilog(p,FiniteField(isog));
        OA:=MaximalOrder(A);
        OA_mod_I,qOA_mod_I,sigma:=SigmaOnQuotientOfOA(isog,p^m*OA);
        PPs_nu:=PlacesOfDieudonneAlgebraSortedBySigmaAbovePlaceOfQF(isog,nu);
        f_nu:=InertiaDegree(nu);
        g_nu:=GCD(a,f_nu); //q=p^a
        assert #PPs_nu eq g_nu;
        e_nu:=RamificationIndex(nu);

        Rs_nu:=[];
        rs_nu:=<>;
        Us_nu:=[];
        us_nu:=<>;
        PPs_nu_m:=[];
        for PP in PPs_nu do
            PP_m:=PP^(e_nu*m);
            Append(~PPs_nu_m,PP_m);
            R,r:=ResidueRing(OA,PP_m);
            U,u:=ResidueRingUnits(OA,PP_m);
            Append(~Rs_nu,R);
            Append(~rs_nu,r);
            Append(~Us_nu,U);
            Append(~us_nu,u);
        end for;
        PPs_nu_m_prod:=&*PPs_nu_m;

        Q,embs,projs:=DirectSum(Rs_nu);
        pr:=map<Algebra(OA) -> Q | x:->&+[embs[i](rs_nu[i](x)) : i in [1..g_nu]], 
                                   y:->CRT(PPs_nu_m,[projs[i](y)@@rs_nu[i] : i in [1..g_nu]])>;
        pi_Q:=pr(pi_A);
        assert forall{x:x in Generators(Q)|pr(x@@pr) eq x};

        U,U_embs,U_projs:=DirectSum(Us_nu);
        U_pr:=map<Algebra(OA) -> U | x:->&+[U_embs[i](x@@us_nu[i]) : i in [1..g_nu]], 
                                     y:->CRT(PPs_nu_m ,[(U_projs[i](y))@us_nu[i] : i in [1..g_nu]])>;
        sigma_U:=hom<U->U | [U.i@@U_pr@qOA_mod_I@sigma@@qOA_mod_I@U_pr : i in [1..Ngens(U)]]>; 
        assert forall{ x : x in Generators(U) | U_pr(x@@U_pr) eq x};

        image_phi:=function(gamma)
            // gamma in US_nu[gnu] = (OA/PP_{nu,gnu}^m)^*
            // phi does the following two steps
            // 1) gamma :-> beta = (1,...,1,gamma) in U = \prod_i US_nu[i] = OA/\prod_i PP_{nu,i}^m
            // 2) beta :-> beta*beta^sigma_Q*...*beta^(sigma_Q^(a-1)) in U
            beta:=&+[i lt g_nu select U_embs[i](Zero(Us_nu[i])) else U_embs[i](gamma):i in [1..g_nu]];
            // Action of the Frobenius on U
            img:=(&+[ i eq 1 select beta else sigma_U(Self(i-1)) : i in [1..a] ]); //in U
            assert sigma_U(img) eq img;
            return img;
        end function;
        phi:=hom<Us_nu[g_nu]->U | [ image_phi(Us_nu[g_nu].i) : i in [1..Ngens(Us_nu[g_nu])]] >;
        
        t_nu:=UniformizersInQFAt_p(isog,[nu])[1]; // in E
        E:=DeligneAlgebra(isog);
        pi:=PrimitiveElement(E);
        val_nu:=Valuation(pi,nu); // in E
        w_nu:=integral_approx(pi,t_nu^val_nu,Dimension(E)*(m+a),[nu]); //FIXME the precision here is very 
                                                                     // likely high enough, but maybe not optimal
        wU:=U_pr(Delta_map(w_nu)); // in E->A->U
        gamma0:=wU@@phi; // in Us[g_nu], the last component of U
        gamma_A:=(&+[i lt g_nu select 
                                U_embs[i](One(A)@@us_nu[i]) else 
                                U_embs[i](gamma0) : i in [1..g_nu]])@@U_pr; // in A
        u0:=Delta_map(t_nu^(Integers()!(val_nu*g_nu/a)));
        beta_A:=(&+[i lt g_nu select 
                                embs[i](rs_nu[i](One(A))) else 
                                embs[i](rs_nu[i](u0)) : i in [1..g_nu]])@@pr; 
        alpha_nu:=gamma_A*beta_A;
        // it is desirable that alpha_nu is not a zero divisor of A
        while IsZeroDivisor(alpha_nu) do
            alpha_nu+:=Random(PPs_nu_m_prod);
        end while;
        // Check that alpha_nu of W-type: 1 in all components but the last one, and with sigma-norm = pi_nu
        assert forall{i:i in [1..g_nu-1]|alpha_nu-1 in PPs_nu_m[i]};
        assert forall{i:i in [1..g_nu]|X-pi_A in PPs_nu_m[i]} where X:=&*[alpha_nu@qOA_mod_I@(sigma^i)@@qOA_mod_I:i in [0..a-1]];
        isog`AlphaWType[nu_Hash]:=<m,alpha_nu,PPs_nu_m_prod>;
    end if;
    _,alpha_nu,PPs_nu_m_prod:=Explode(isog`AlphaWType[nu_Hash]);
    return alpha_nu,PPs_nu_m_prod;
end intrinsic;

intrinsic AlphaDualAtNonConjStablePlace(isog::IsogenyClassFq,nu::AlgEtQIdl,m::RngIntElt)->AlgEtQElt,AlgEtQElt
{Given an isogeny class isog, a non-conjugate stable place nu of the DeligneAlgebra and a positive integer m, returns // TODO 
// return alpha_nu,q_alpha_nu 
}
    if not assigned isog`AlphaDualAtNonConjStablePlace then
        isog`AlphaDualAtNonConjStablePlace:=AssociativeArray();
    end if;
    nu_Hash:=myHash(nu);
    // The cache stores <m,alpha_nu,q_alpha_nu>, where m is the precision of the computation. A request at a
    // larger precision recomputes the elements, a request at a smaller one returns the stored ones, which are
    // correct also at the smaller precision. The recomputed elements can differ from the stored ones, since the
    // preimages taken below are not unique. This is harmless: delta_nu=1 for every choice, and the only caller,
    // SemilinearOperatorsDualComp, is computed once for each isogeny class.
    if not IsDefined(isog`AlphaDualAtNonConjStablePlace,nu_Hash) or
                                                    isog`AlphaDualAtNonConjStablePlace[nu_Hash][1] lt m then
        m2:=2*m; // later we need to take the pre-image on RR:=Rs_nu[g_nu] by the multiplication by the 
                 // the exact element u0. I think we need to double the precision to make sure that q_alpha_nu
                 // is computed at precision m.
        _,_,_,_,A,pi_A,_,Delta_map:=DieudonneAlgebraCommEndAlg(isog);
        p:=CharacteristicFiniteField(isog);
        q:=FiniteField(isog);
        a:=Ilog(p,FiniteField(isog));
        OA:=MaximalOrder(A);
        OA_mod_I,qOA_mod_I,sigma:=SigmaOnQuotientOfOA(isog,p^m2*OA);
        PPs_nu:=PlacesOfDieudonneAlgebraSortedBySigmaAbovePlaceOfQF(isog,nu);
        f_nu:=InertiaDegree(nu);
        g_nu:=GCD(a,f_nu); //q=p^a
        assert #PPs_nu eq g_nu;
        e_nu:=RamificationIndex(nu);

        Rs_nu:=[];
        rs_nu:=<>;
        Us_nu:=[];
        us_nu:=<>;
        PPs_nu_m2:=[];
        for PP in PPs_nu do
            PP_m2:=PP^(e_nu*m2);
            Append(~PPs_nu_m2,PP_m2);
            R,r:=ResidueRing(OA,PP_m2);
            U,u:=ResidueRingUnits(OA,PP_m2);
            Append(~Rs_nu,R);
            Append(~rs_nu,r);
            Append(~Us_nu,U);
            Append(~us_nu,u);
        end for;
        PPs_nu_m2_prod:=&*PPs_nu_m2;
        Q,embs,projs:=DirectSum(Rs_nu);
        pr:=map<Algebra(OA) -> Q | x:->&+[embs[i](rs_nu[i](x)) : i in [1..g_nu]], 
                                   y:->CRT(PPs_nu_m2,[projs[i](y)@@rs_nu[i] : i in [1..g_nu]])>;
        pi_Q:=pr(pi_A);
        assert forall{x:x in Generators(Q)|pr(x@@pr) eq x};
        U,U_embs,U_projs:=DirectSum(Us_nu);
        U_pr:=map<Algebra(OA) -> U | x:->&+[U_embs[i](x@@us_nu[i]) : i in [1..g_nu]], 
                                     y:->CRT(PPs_nu_m2,[(U_projs[i](y))@us_nu[i] : i in [1..g_nu]])>;
        sigma_U:=hom<U->U | [U.i@@U_pr@qOA_mod_I@sigma@@qOA_mod_I@U_pr : i in [1..Ngens(U)]]>; 
        assert forall{ x : x in Generators(U) | U_pr(x@@U_pr) eq x};

        image_phi:=function(gamma)
            // gamma in US_nu[gnu] = (OA/PP_{nu,gnu}^m2)^*
            // phi does the following two steps
            // 1) gamma :-> beta = (1,...,1,gamma) in U = \prod_i US_nu[i] = OA/\prod_i PP_{nu,i}^m2
            // 2) beta :-> beta*beta^sigma_Q*...*beta^(sigma_Q^(a-1)) in U
            beta:=&+[i lt g_nu select U_embs[i](Zero(Us_nu[i])) else U_embs[i](gamma):i in [1..g_nu]];
            // Action of the Frobenius on U
            img:=(&+[ i eq 1 select beta else sigma_U(Self(i-1)) : i in [1..a] ]); //in U
            assert sigma_U(img) eq img;
            return img;
        end function;
        phi:=hom<Us_nu[g_nu]->U | [ image_phi(Us_nu[g_nu].i) : i in [1..Ngens(Us_nu[g_nu])]] >;
        
        t_nu:=UniformizersInQFAt_p(isog,[nu])[1]; // in E
        E:=DeligneAlgebra(isog);
        pi:=PrimitiveElement(E);
        val_nu:=Valuation(pi,nu); // in E
        w_nu:=integral_approx(pi,t_nu^val_nu,Dimension(E)*(m2+a),[nu]);
        wU:=U_pr(Delta_map(w_nu)); // in E->A->U
        gamma0:=wU@@phi; // in Us[g_nu], the last component of U
        gamma_A:=(&+[i lt g_nu select 
                                U_embs[i](One(A)@@us_nu[i]) else 
                                U_embs[i](gamma0) : i in [1..g_nu]])@@U_pr; // in A
        u0:=Delta_map(t_nu^(Integers()!(val_nu*g_nu/a)));
        beta_A:=(&+[i lt g_nu select 
                                embs[i](rs_nu[i](One(A))) else 
                                embs[i](rs_nu[i](u0)) : i in [1..g_nu]])@@pr; 
        alpha_nu:=gamma_A*beta_A;
        // it is desirable that alpha_nu is not a zero divisor of A
        while IsZeroDivisor(alpha_nu) do
            alpha_nu+:=Random(PPs_nu_m2_prod);
        end while;
        // Check that alpha_nu of W-type: 1 in all components but the last one, and with sigma-norm = pi_nu
        assert forall{i:i in [1..g_nu-1]|alpha_nu-1 in PPs_nu_m2[i]};
        assert forall{i:i in [1..g_nu]|X-pi_A in PPs_nu_m2[i]} where X:=&*[alpha_nu@qOA_mod_I@(sigma^i)@@qOA_mod_I:i in [0..a-1]];

        Rs_nu:=[];
        rs_nu:=<>;
        Us_nu:=[];
        us_nu:=<>;
        PPs_nu_m:=[];
        for PP in PPs_nu do
            PP_m:=PP^(e_nu*m);
            Append(~PPs_nu_m,PP_m);
            R,r:=ResidueRing(OA,PP_m);
            U,u:=ResidueRingUnits(OA,PP_m);
            Append(~Rs_nu,R);
            Append(~rs_nu,r);
            Append(~Us_nu,U);
            Append(~us_nu,u);
        end for;
        PPs_nu_m_prod:=&*PPs_nu_m;
        Q,embs,projs:=DirectSum(Rs_nu);
        pr:=map<Algebra(OA) -> Q | x:->&+[embs[i](rs_nu[i](x)) : i in [1..g_nu]], 
                                   y:->CRT(PPs_nu_m,[projs[i](y)@@rs_nu[i] : i in [1..g_nu]])>;
        pi_Q:=pr(pi_A);
        assert forall{x:x in Generators(Q)|pr(x@@pr) eq x};
        U,U_embs,U_projs:=DirectSum(Us_nu);
        U_pr:=map<Algebra(OA) -> U | x:->&+[U_embs[i](x@@us_nu[i]) : i in [1..g_nu]], 
                                     y:->CRT(PPs_nu_m,[(U_projs[i](y))@us_nu[i] : i in [1..g_nu]])>;
        RR:=Rs_nu[g_nu];
        rr:=rs_nu[g_nu];
        mult_u0:=hom<RR->RR|[((RR.i@@rr)*u0)@rr : i in [1..Ngens(RR)]]>;
        q_u0:=(rr(A!q))@@mult_u0;
        q_gamma_A:=(-U_pr(gamma_A))@@U_pr; // in A
        q_beta_A:=(&+[i lt g_nu select 
                                embs[i](rs_nu[i](A!q)) else 
                                embs[i](q_u0) : i in [1..g_nu]])@@pr; // in A 
        q_alpha_nu:=q_gamma_A*q_beta_A; // in OA, at precision m
        assert alpha_nu*q_alpha_nu - q in PPs_nu_m_prod;
        isog`AlphaDualAtNonConjStablePlace[nu_Hash]:=<m,alpha_nu,q_alpha_nu>;
    end if;
    _,alpha_nu,q_alpha_nu:=Explode(isog`AlphaDualAtNonConjStablePlace[nu_Hash]);
    return alpha_nu,q_alpha_nu;
end intrinsic;

rho_id_from_scratch:=function(isog,nu,m)
// Input: a conjugate stable place nu of the DeligneAlgebra such that the CM-involution fixes the places of A
//        above nu, and a positive integer m.
// Output: alpha_nu, delta_inv_nu and delta1_inv, computed with the construction of the Computational Appendix:
//        alpha_nu is of W-type, (1,...,1,u_nu), modulo PPs[i]^(e_nu*(m+g_nu)), delta_inv_nu=delta_nu^-1 satisfies
//        Property (*) and bar(delta_nu)=delta_nu modulo PPs[i]^(e_nu*m), and delta1_inv is the solution D of
//        D/tau(D)=u_nu*bar(u_nu)/p^g_nu, bar(D)=D, correct at the last place PPs[g_nu] only (tau=sigma^g_nu).
// The elements u_nu and D are preimages under homomorphisms of finite groups, hence determined only up to a
// kernel, and the preimage returned depends on m: see AlphaDualAtConjStablePlaceRhoId, which calls this function
// at a fixed precision only.
    _,_,_,_,A,pi_A,_,Delta_map:=DieudonneAlgebraCommEndAlg(isog);
    bar_onA:=BarOnDieudonneAlgebra(isog);
    p:=CharacteristicFiniteField(isog);
    q:=FiniteField(isog);
    a:=Ilog(p,q);
    OA:=MaximalOrder(A);
    PPs_nu:=PlacesOfDieudonneAlgebraSortedBySigmaAbovePlaceOfQF(isog,nu);
    f_nu:=InertiaDegree(nu);
    g_nu:=GCD(a,f_nu); //q=p^a
    assert #PPs_nu eq g_nu;
    e_nu:=RamificationIndex(nu);

    // In the construction of delta_nu, we need to divide by p^g_nu. 
    // We increase the precision accordingly.
    m2:=m+g_nu;
    OA_mod_I,qOA_mod_I,sigma:=SigmaOnQuotientOfOA(isog,p^m2*OA);

    Rs_nu:=[];
    rs_nu:=<>;
    Us_nu:=[];
    us_nu:=<>;
    PPs_nu_m2:=[];
    for PP in PPs_nu do
        PP_m2:=PP^(e_nu*m2);
        Append(~PPs_nu_m2,PP_m2);
        R,r:=ResidueRing(OA,PP_m2);
        U,u:=ResidueRingUnits(OA,PP_m2);
        Append(~Rs_nu,R);
        Append(~rs_nu,r);
        Append(~Us_nu,U);
        Append(~us_nu,u);
    end for;
    PPs_nu_m2_prod:=&*PPs_nu_m2;

    Q,embs,projs:=DirectSum(Rs_nu);
    pr:=map<Algebra(OA) -> Q | x:->&+[embs[i](rs_nu[i](x)) : i in [1..g_nu]], 
                               y:->CRT(PPs_nu_m2,[projs[i](y)@@rs_nu[i] : i in [1..g_nu]])>;
    pi_Q:=pr(pi_A);
    assert forall{x:x in Generators(Q)|pr(x@@pr) eq x};

    U,U_embs,U_projs:=DirectSum(Us_nu);
    U_pr:=map<Algebra(OA) -> U | x:->&+[U_embs[i](x@@us_nu[i]) : i in [1..g_nu]], 
                                 y:->CRT(PPs_nu_m2,[(U_projs[i](y))@us_nu[i] : i in [1..g_nu]])>;
    sigma_U:=hom<U->U | [U.i@@U_pr@qOA_mod_I@sigma@@qOA_mod_I@U_pr : i in [1..Ngens(U)]]>; 
    assert forall{ x : x in Generators(U) | U_pr(x@@U_pr) eq x};

    image_phi:=function(gamma)
        // gamma in US_nu[gnu] = (OA/PP_{nu,gnu}^m)^*
        // phi does the following two steps
        // 1) gamma :-> beta = (1,...,1,gamma) in U = \prod_i US_nu[i] = OA/\prod_i PP_{nu,i}^m
        // 2) beta :-> beta*beta^sigma_Q*...*beta^(sigma_Q^(a-1)) in U
        beta:=&+[i lt g_nu select U_embs[i](Zero(Us_nu[i])) else U_embs[i](gamma):i in [1..g_nu]];
        // Action of the Frobenius on U
        img:=(&+[ i eq 1 select beta else sigma_U(Self(i-1)) : i in [1..a] ]); //in U
        assert sigma_U(img) eq img;
        return img;
    end function;
    phi:=hom<Us_nu[g_nu]->U | [ image_phi(Us_nu[g_nu].i) : i in [1..Ngens(Us_nu[g_nu])]] >;
    
    t_nu:=UniformizersInQFAt_p(isog,[nu])[1]; // in E
    E:=DeligneAlgebra(isog);
    pi:=PrimitiveElement(E);
    val_nu:=Valuation(pi,nu); // in E
    w_nu:=integral_approx(pi,t_nu^val_nu,Dimension(E)*(m2+a),[nu]);
    wU:=U_pr(Delta_map(w_nu)); // in E->A->U
    gamma0:=wU@@phi; // in Us[g_nu], the last component of U
    gamma_A:=(&+[i lt g_nu select 
                            U_embs[i](One(A)@@us_nu[i]) else 
                            U_embs[i](gamma0) : i in [1..g_nu]])@@U_pr; // in A
    u0:=Delta_map(t_nu^(Integers()!(val_nu*g_nu/a)));
    beta_A:=(&+[i lt g_nu select 
                            embs[i](rs_nu[i](One(A))) else 
                            embs[i](rs_nu[i](u0)) : i in [1..g_nu]])@@pr; 
    alpha_nu:=gamma_A*beta_A;
    // it is desirable that alpha_nu is not a zero divisor of A
    while IsZeroDivisor(alpha_nu) do
        alpha_nu+:=Random(PPs_nu_m2_prod);
    end while;
    // Check that alpha_nu of W-type: 1 in all components but the last one, and with sigma-norm = pi_nu
    assert forall{i:i in [1..g_nu-1]|alpha_nu-1 in PPs_nu_m2[i]};
    assert forall{i:i in [1..g_nu]|X-pi_A in PPs_nu_m2[i]} where X:=&*[alpha_nu@qOA_mod_I@(sigma^i)@@qOA_mod_I:i in [0..a-1]];

    // We want to compute delta_inv_nu:=delta_nu^-1, where
    //     delta_nu=delta_1*(1,1/p,...,1/p^(g_nu-1))
    // with delta_1 totally real satisfying 
    //     tau(delta_1)/delta_1 = u_nu*bar(u_nu)/p^g_nu.
    // So, we get 
    //     delta_inv_nu=delta_inv_1*(1,p,...,p^(g-1))
    // with delta_inv_1 totally real satisfying
    //     delta_inv_1/tau(delta_inv_1) = u_nu*bar(u_nu)/p^g_nu.
    // Here delta_inv_1 is computed in the residue ring at the last place PPs[g_nu] only, and the
    // component of delta_inv_nu at PPs[i] is sigma^(g_nu-i) of it, times p^(i-1): the places are sorted so
    // that sigma(PPs[i+1])=PPs[i], hence the component of sigma(x) at PPs[i] is determined by the one of x
    // at PPs[i+1], and Property (*), alpha*bar(alpha)*sigma(delta_inv)=p*delta_inv, reads
    //     sigma(delta_inv)_i = p*delta_inv_i                         for i<g_nu (alpha is 1 there),
    //     u_nu*bar(u_nu)*sigma(delta_inv)_g_nu = p*delta_inv_g_nu,
    // which holds exactly when delta_inv_i=sigma^(g_nu-i)(delta_inv_1)*p^(i-1) and delta_inv_1 is as above.
    pg_nu:=A!(p^g_nu);
    a_div_g_nu:=Integers()!(a/g_nu);
    U:=&*[alpha_nu@qOA_mod_I@(sigma^i)@@qOA_mod_I:i in [0..g_nu-1]]; // = (u_nu,...,u_nu) in A
    bU:=bar_onA(U);
    pA:=PlacesAboveRationalPrime(A,p);
    UbU:=U*bU;
    UU:=integral_approx(UbU,pg_nu,Dimension(A)*(m+g_nu),PlacesOfDieudonneAlgebraSortedBySigmaAbovePlaceOfQF(isog,nu)); //FIXME the precision here is likely high enough, but maybe not optimal
    assert U in OA;
    assert bU in OA;
    assert UU in OA;
    assert Valuation(UU,P) eq 0 where P:=PlacesOfDieudonneAlgebraSortedBySigmaAbovePlaceOfQF(isog,nu)[g_nu];
    PPs_nu_m:=[PP^(e_nu*m):PP in PlacesOfDieudonneAlgebraSortedBySigmaAbovePlaceOfQF(isog,nu)];
    PPs_nu_m_prod:=&*(PPs_nu_m);
    assert forall{k:k in [1..g_nu]|&*[bU@qOA_mod_I@(sigma^(g_nu*i))@@qOA_mod_I:i in [0..a_div_g_nu-1]]-(q/pi_A) in PPs_nu_m[k]};
    assert forall{k:k in [1..g_nu]|&*[ U@qOA_mod_I@(sigma^(g_nu*i))@@qOA_mod_I:i in [0..a_div_g_nu-1] ]-pi_A in PPs_nu_m[k]};
    assert forall{k:k in [1..g_nu]|&*[UU@qOA_mod_I@(sigma^(g_nu*i))@@qOA_mod_I:i in [0..a_div_g_nu-1]]-1 in PPs_nu_m[k]};
    U_gnu,u_gnu:=ResidueRingUnits(OA,PPs_nu_m[g_nu]);
    UU:=UU@@u_gnu; // in U_gnu

    bar_onU_gnu_over_id:=iso<U_gnu->U_gnu|[(U_gnu.i@u_gnu@bar_onA@@u_gnu)-U_gnu.i :i in [1..Ngens(U_gnu)]]>;
    U_gnu_TP:=Kernel(bar_onU_gnu_over_id);
    // tau = sigma^g_nu
    tau:=iso<U_gnu->U_gnu|[U_gnu.i@u_gnu@qOA_mod_I@(sigma^g_nu)@@qOA_mod_I@@u_gnu :i in [1..Ngens(U_gnu)]]>;
    assert forall{i:i in [1..Ngens(U_gnu)]|(tau^(a_div_g_nu))(U_gnu.i) eq U_gnu.i};
    // id/tau, i.e. x -> x/tau(x) (written additively in U_gnu_TP), only on U_gnu_TP
    id_over_tau:=hom<U_gnu_TP->U_gnu_TP|[U_gnu_TP.i-U_gnu_TP!((U_gnu_TP.i@tau)) :i in [1..Ngens(U_gnu_TP)]]>;
    assert &+[UU@(tau^i) :i in [0..(a_div_g_nu)-1]] eq Zero(U_gnu); // N_{LE_nu/E_nu} = 1
    delta1_inv:=((U_gnu_TP!UU)@@id_over_tau)@u_gnu; //in A, correct at PPs[g_nu] only
    // The component at PPs[i] is sigma^(g_nu-i)(delta1_inv)*p^(i-1), see the comment above. The residues
    // of the lift delta1_inv at the other places PPs[i] are arbitrary, so using delta1_inv itself there can
    // break Property (*) when g_nu>=2: it does for x^4+8*x^3+64*x^2+512*x+4096 over F_64 (see the tests).
    // The precision m2 of sigma exceeds m, and sigma^(g_nu-i) maps PPs[g_nu]^(e_nu*m) onto PPs[i]^(e_nu*m).
    delta_inv_nu:=CRT(PPs_nu_m,[ (i eq g_nu select delta1_inv else
                                  delta1_inv@qOA_mod_I@(sigma^(g_nu-i))@@qOA_mod_I)*p^(i-1) : i in [1..g_nu]]);
    while IsZeroDivisor(delta_inv_nu) do
        delta_inv_nu+:=Random(PPs_nu_m_prod);
    end while;
    // Property (*) and bar(delta)=delta at every place above nu, modulo PPs[i]^(e_nu*m)
    assert2 forall{ P : P in PPs_nu_m | alpha_nu*bar_onA(alpha_nu)*(delta_inv_nu@qOA_mod_I@sigma@@qOA_mod_I)
                                        -p*delta_inv_nu in P and bar_onA(delta_inv_nu)-delta_inv_nu in P };
    return alpha_nu,delta_inv_nu,delta1_inv;
end function;

rho_id_lift:=function(isog,nu,m,alpha_nu,D)
// Input: nu as in rho_id_from_scratch, a positive integer m, and alpha_nu=(1,...,1,u), D as returned by
//        rho_id_from_scratch, or by a previous call of this function, at a precision smaller than m.
// Output: alpha_nu', delta_inv_nu' and D' at precision m, in the sense of rho_id_from_scratch, with u' congruent
//        to u and D' to D at relative level >=1 at PPs[g_nu], that is u'/u and D'/D are in 1+PPs[g_nu].
// The lift is the Newton iteration of the note on the lift of alpha and delta (Section 4 there). Write K for the
// completion of A at P:=PPs[g_nu], which is an unramified extension of E_nu of degree n_nu=a/g_nu with Galois group
// generated by tau=sigma^g_nu, and N, Tr for the norm and the trace of K/E_nu. Fix theta in L with Tr(theta)=1.
// Then:
//    - u':=u*(1-theta*eps) with eps:=N(u)/pi-1 satisfies N(u') in pi*(1+P^(2k)) if N(u) is in pi*(1+P^k);
//    - D':=D*(1+z) with rho:=w*tau(D)/D-1, w:=u*bar(u)/p^g_nu, c_j:=sum_(i<=j) tau^i(rho) and
//      z:=sum_(j<n_nu) c_j*tau^j(theta) satisfies D'/tau(D') in w*(1+P^(2k)) if D/tau(D) is in w*(1+P^k).
// Both corrections lie in 1+P^k with k>=1, so u' and D' have the same valuations as u and D, and the same
// residues after the divisions made by the local signs: the signs computed from the lifted elements are the ones
// computed from the given elements (Corollary 4.5 of the note). No unit group at the new precision is computed.
// We work modulo p^M with M:=m+a+g_nu, which suffices by Lemma 5.1 of the note.
    L,OL,_,_,A,pi_A,_,_,_,A_as_vector_space_over_L_data:=DieudonneAlgebraCommEndAlg(isog);
    bar_onA:=BarOnDieudonneAlgebra(isog);
    p:=CharacteristicFiniteField(isog);
    a:=Ilog(p,FiniteField(isog));
    OA:=MaximalOrder(A);
    PPs_nu:=PlacesOfDieudonneAlgebraSortedBySigmaAbovePlaceOfQF(isog,nu);
    g_nu:=GCD(a,InertiaDegree(nu));
    assert #PPs_nu eq g_nu;
    n_nu:=a div g_nu;
    e_nu:=RamificationIndex(nu);
    P:=PPs_nu[g_nu];
    M:=m+a+g_nu;
    _,qOA,sigma:=SigmaOnQuotientOfOA(isog,p^M*OA);
    sigma_g:=sigma^g_nu;
    // red(x) is a representative of x modulo p^M, to keep the size of the elements small
    red:=func< x | x@qOA@@qOA >;
    tau:=func< x | x@qOA@sigma_g@@qOA >;
    // the norm and the trace of K/E_nu, correct at P modulo P^(e_nu*M)
    norm_tau:=function(x)
        y:=x; t:=x;
        for i in [1..n_nu-1] do
            t:=tau(t);
            y:=red(y*t);
        end for;
        return y;
    end function;
    trace_tau:=function(x)
        y:=x; t:=x;
        for i in [1..n_nu-1] do
            t:=tau(t);
            y:=y+t;
        end for;
        return red(y);
    end function;
    // The divisions are made in the completion K of A at P, computed once. The function integral_approx would
    // do the same, but it factors the ideal generated by the divisor at each call, which is too slow when A is
    // large: on x^4+8*x^3+64*x^2+512*x+4096 over F_64 (A of dimension 24) the lift did not finish in 28 minutes
    // with integral_approx, and takes 1 second with the completion.
    // About MinPrecision: the precision of K counts in powers of the uniformizer of P, not of p, so P^(e_nu*k)
    // corresponds to the precision e_nu*k; and a quotient x/y has absolute precision MinPrecision-v_P(y).
    // Both facts were checked in Magma on the F_27 class x^4-9*x^3+54*x^2-243*x+729, where e_nu=2: with
    // MinPrecision 10, the valuation of 3 is 2 and 1/3 has absolute precision 8. The divisors below are pi,
    // p^g_nu, 2 and units, whose valuations at P are at most the one of q, that is e_nu*a. So with MinPrecision
    // e_nu*(M+a) every quotient is correct modulo P^(e_nu*M), which is the working precision. In any case, the
    // stopping conditions of the loops below and the assertions are computed with exact arithmetic in A, so a
    // loss of precision in K would make an assertion fail, not return wrong elements.
    // The preimages are 0 at the places of A not above P: only the components at P matter.
    _,mP:=Completion(P : MinPrecision:=e_nu*(M+a));
    div_at_P:=function(x,y)
        // an element of OA congruent at P to x/y, which is assumed to be integral at P
        z:=(mP(x)/mP(y))@@mP;
        assert z in OA;
        return z;
    end function;

    // theta in L with Tr(theta)=1. If p does not divide n_nu one could take 1/n_nu, but e.g. for a=3, g_nu=1 and
    // p=3 this is not integral. In general, the trace of K/E_nu restricted to L is the trace of L/(L meet E_nu),
    // which is unramified, so the trace of some element x of the Z-basis of OL is a unit t at P, and we take x/t.
    // The CM-involution is the identity on L, so bar(theta)=theta.
    mAW:=A_as_vector_space_over_L_data[3]; // A -> L+pi*L+...+pi^(deg(h)-1)*L
    W:=Codomain(mAW);
    L_to_A:=func< x | (W!([L!x] cat [Zero(L) : i in [2..Dimension(W)]]))@@mAW >;
    found:=false;
    for x in Basis(OL) do
        xA:=L_to_A(x);
        t:=trace_tau(xA);
        if not t in P then
            theta:=div_at_P(xA,t);
            found:=true;
            break;
        end if;
    end for;
    assert found;
    taus_theta:=[ i eq 1 select theta else tau(Self(i-1)) : i in [1..n_nu] ];
    assert &+taus_theta-1 in P^(e_nu*m);

    // u: Newton steps until N(u)=pi modulo pi*P^(e_nu*(m+g_nu)), which implies the precision m+g_nu of alpha_nu.
    // The valuation of pi at P is at most the one of q, that is e_nu*a, so the check is meaningful modulo p^M.
    u:=alpha_nu; // only its component at P is used
    // the stored elements, to check at the end that the lifted ones are congruent to them at relative level 1
    u_s:=alpha_nu;
    D_s:=D;
    target_u:=P^(Valuation(pi_A,P)+e_nu*(m+g_nu));
    done:=false;
    for iter in [1..64] do
        Nu:=norm_tau(u);
        vprintf AlphaDualAtConjStablePlaceRhoId,2 : "u: iteration %o, valuation of N(u)-pi at P: %o (target %o)\n",
                                    iter,Valuation(Nu-pi_A,P),Valuation(pi_A,P)+e_nu*(m+g_nu);
        if Nu-pi_A in target_u then
            done:=true;
            break;
        end if;
        // u':=u*(1-theta*eps)=u-theta*u*(N(u)-pi)/pi, and u*(N(u)-pi)/pi is integral
        y:=div_at_P(red(u*(Nu-pi_A)),pi_A);
        u:=red(u-theta*y);
    end for;
    assert done;
    // u'/u is in 1+P: same valuation and, after the divisions made by the local signs, same residues
    assert u-u_s in P^(Valuation(u_s,P)+1);

    // D: the stored D satisfies bar(D)=D only modulo the precision m_s at which it was computed. We replace it by
    // (D+bar(D))/2, which is fixed by bar modulo p^M, and congruent to D at relative level e_nu*(m_s-1)>=1 also for
    // p=2, because bar(D)-D is in P^(e_nu*m_s) and m_s>=3.
    D:=red(div_at_P(D+bar_onA(D),A!2));
    // w=u*bar(u)/p^g_nu is a unit at P
    w:=red(div_at_P(u*bar_onA(u),A!(p^g_nu)));
    target_D:=P^(e_nu*m);
    done:=false;
    for iter in [1..64] do
        r:=red(w*tau(D))-D; // = D*rho
        vprintf AlphaDualAtConjStablePlaceRhoId,2 : "D: iteration %o, valuation of w*tau(D)-D at P: %o (target %o)\n",
                                    iter,Valuation(r,P),e_nu*m;
        if r in target_D then
            done:=true;
            break;
        end if;
        rho:=div_at_P(r,D);
        // z=sum_(j<n_nu) c_j*tau^j(theta) with c_j=sum_(i<=j) tau^i(rho), which satisfies
        // z-tau(z)=rho-Tr(rho)*theta (Lemma 4.2 of the note)
        c:=rho; t:=rho;
        z:=c*taus_theta[1];
        for j in [1..n_nu-1] do
            t:=tau(t);
            c:=c+t;
            z:=z+c*taus_theta[j+1];
        end for;
        D:=red(D*(One(A)+z));
    end for;
    assert done;
    assert bar_onA(D)-D in target_D;
    // D'/D is in 1+P, as for u: D is a unit at P
    assert D-D_s in P;

    // alpha_nu=(1,...,1,u) and delta_inv_nu with components sigma^(g_nu-i)(D)*p^(i-1), as in rho_id_from_scratch
    PPs_nu_m_g:=[ PP^(e_nu*(m+g_nu)) : PP in PPs_nu ];
    alpha_nu:=CRT(PPs_nu_m_g,[ i eq g_nu select u else One(A) : i in [1..g_nu] ]);
    while IsZeroDivisor(alpha_nu) do
        alpha_nu+:=Random(&*PPs_nu_m_g);
    end while;
    assert forall{ PP : PP in PPs_nu_m_g | X-pi_A in PP }
                            where X:=&*[ alpha_nu@qOA@(sigma^i)@@qOA : i in [0..a-1] ];
    PPs_nu_m:=[ PP^(e_nu*m) : PP in PPs_nu ];
    delta_inv_nu:=CRT(PPs_nu_m,[ (i eq g_nu select D else D@qOA@(sigma^(g_nu-i))@@qOA)*p^(i-1) : i in [1..g_nu] ]);
    while IsZeroDivisor(delta_inv_nu) do
        delta_inv_nu+:=Random(&*PPs_nu_m);
    end while;
    // Property (*) at P=PPs[g_nu], modulo P^(e_nu*m): there it reads u*bar(u)*tau(D)=p^g_nu*D, which holds
    // because D=w*tau(D) modulo P^(e_nu*m) and w=u*bar(u)/p^g_nu modulo P^(e_nu*M). At the other places it
    // follows from the components sigma^(g_nu-i)(D)*p^(i-1) (Lemma 2.1 of the note), and it is checked at
    // assertion level 2 only, together with bar(delta)=delta, as in rho_id_from_scratch.
    assert alpha_nu*bar_onA(alpha_nu)*(delta_inv_nu@qOA@sigma@@qOA)-p*delta_inv_nu in PPs_nu_m[g_nu];
    // Property (*) and bar(delta)=delta at every place above nu, modulo PPs[i]^(e_nu*m)
    assert2 forall{ PP : PP in PPs_nu_m | alpha_nu*bar_onA(alpha_nu)*(delta_inv_nu@qOA@sigma@@qOA)
                                          -p*delta_inv_nu in PP and bar_onA(delta_inv_nu)-delta_inv_nu in PP };
    return alpha_nu,delta_inv_nu,D;
end function;

intrinsic AlphaDualAtConjStablePlaceRhoId(isog::IsogenyClassFq,nu::AlgEtQIdl,m::RngIntElt)->AlgEtQElt,AlgEtQElt
{Given an isogeny class isog, a conjugate stable place nu of the DeligneAlgebra such that the action of the CM-involution on the places above nu is the ideantity and a positive integer m, returns // TODO 
// alpha_nu of W-type and delta_nu ...
}
    if not assigned isog`AlphaDualAtConjStablePlaceRhoId then
        isog`AlphaDualAtConjStablePlaceRhoId:=AssociativeArray();
    end if;
    nu_Hash:=myHash(nu);
    // The cache stores <m_s,alpha_nu,delta_inv_nu,D>, where m_s is the precision of the stored elements and D is
    // the solution of D/tau(D)=u_nu*bar(u_nu)/p^g_nu at the last place above nu (see rho_id_from_scratch).
    // The construction of alpha_nu and delta_nu takes preimages under homomorphisms of finite groups, so the
    // elements it returns depend on the precision, and so can the local signs computed from them, hence the
    // admissible CM-types: e.g. for x^4-9*x^3+54*x^2-243*x+729 over F_27 the admissible CM-types are [2,3] or [1,4]
    // depending on the precision of the first computation. Since the local signs and the dual computations ask
    // for different precisions, the elements are computed from scratch only once, at the precision a+g_nu+2 of
    // the local signs, whatever m is. A request at a larger precision lifts the stored elements by Newton
    // iteration (rho_id_lift), which keeps them congruent to the stored ones, and does not change the local
    // signs; a request at a smaller precision returns the stored elements. So all the elements returned for nu
    // in a session give the same local signs.
    if not IsDefined(isog`AlphaDualAtConjStablePlaceRhoId,nu_Hash) then
        p:=CharacteristicFiniteField(isog);
        a:=Ilog(p,FiniteField(isog));
        g_nu:=GCD(a,InertiaDegree(nu));
        m_b:=a+g_nu+2;
        alpha_nu,delta_inv_nu,D:=rho_id_from_scratch(isog,nu,m_b);
        isog`AlphaDualAtConjStablePlaceRhoId[nu_Hash]:=<m_b,alpha_nu,delta_inv_nu,D>;
    end if;
    m_s,alpha_nu,delta_inv_nu,D:=Explode(isog`AlphaDualAtConjStablePlaceRhoId[nu_Hash]);
    if m_s lt m then
        alpha_nu,delta_inv_nu,D:=rho_id_lift(isog,nu,m,alpha_nu,D);
        isog`AlphaDualAtConjStablePlaceRhoId[nu_Hash]:=<m,alpha_nu,delta_inv_nu,D>;
    end if;
    return alpha_nu,delta_inv_nu;
end intrinsic;

intrinsic AlphaDualAtConjStablePlaceRhoNotId(isog::IsogenyClassFq,nu::AlgEtQIdl,m::RngIntElt)->AlgEtQElt
{Given an isogeny class isog, a conjugate stable place nu of the DeligneAlgebra such that the action of the CM-involution on the places above nu is a permutation of order 2 and a positive integer m, returns // TODO 
// alpha_nu 
}
    if not assigned isog`AlphaDualAtConjStablePlaceRhoNotId then
        isog`AlphaDualAtConjStablePlaceRhoNotId:=AssociativeArray();
    end if;
    nu_Hash:=myHash(nu);
    // The cache stores <m,alpha_nu>, where m is the precision of the computation. A request at a larger
    // precision recomputes alpha_nu, a request at a smaller one returns the stored alpha_nu, which is correct
    // also at the smaller precision. The recomputed alpha_nu can differ from the stored one, since the
    // preimages taken below are not unique. This is harmless: delta_nu=1 for every choice; the local sign at
    // nu (AdmissibleCMType.m) reads only the valuations of alpha_nu at the places above nu, which are the same
    // for every choice (alpha_nu is 1, p, or a unit times 1 or p at each of them, see the asserts below); and
    // SemilinearOperatorsDualComp, the other caller, is computed once for each isogeny class.
    if not IsDefined(isog`AlphaDualAtConjStablePlaceRhoNotId,nu_Hash) or
                                                isog`AlphaDualAtConjStablePlaceRhoNotId[nu_Hash][1] lt m then
        p:=CharacteristicFiniteField(isog);
        a:=Ilog(p,FiniteField(isog));
        assert IsEven(a);
        pa2:=p^(a div 2);
        E:=DeligneAlgebra(isog);
        OE:=MaximalOrder(E);
        pi:=PrimitiveElement(E);
        m2:=m+a; // This is to take into account the multiplication by p at the end and the division by p^(a/2).
        e_nu:=RamificationIndex(nu);

        // pi/p^(a/2) is in OE_nu^*, we want gamma such that bar(gamma)/gamma = pi/p^(a/2).
        UE,uE:=ResidueRingUnits(OE,nu^(e_nu*m2)); // uE:UE->OE
        bar_id:=iso<UE->UE|[-UE.i+(ComplexConjugate(UE.i@uE)@@uE):i in [1..Ngens(UE)]]>;

        pE0,pE01,pE1:=PlacesOfQFAbove_p(isog);
        pE:=pE0 cat pE01 cat pE1;
        pi_pa2:=integral_approx(pi,E!pa2,e_nu*m2,[nu]);
        gamma:=pi_pa2@@uE@@bar_id@uE;
        assert (ComplexConjugate(gamma)-pi_pa2*gamma) in nu^(e_nu*m2);

        _,_,_,_,A,pi_A,_,Delta_map:=DieudonneAlgebraCommEndAlg(isog);
        bar_onA:=BarOnDieudonneAlgebra(isog);
        OA:=MaximalOrder(A);
        OA_mod_I,qOA_mod_I,sigma:=SigmaOnQuotientOfOA(isog,p^m2*OA);
        PPs_nu:=PlacesOfDieudonneAlgebraSortedBySigmaAbovePlaceOfQF(isog,nu);
        f_nu:=InertiaDegree(nu);
        g_nu:=GCD(a,f_nu); //q=p^a
        assert #PPs_nu eq g_nu;

        Rs_nu:=[];
        rs_nu:=<>;
        Us_nu:=[];
        us_nu:=<>;
        PPs_nu_m2:=[];
        for PP in PPs_nu do
            PP_m2:=PP^(e_nu*m2);
            Append(~PPs_nu_m2,PP_m2);
            R,r:=ResidueRing(OA,PP_m2);
            U,u:=ResidueRingUnits(OA,PP_m2);
            Append(~Rs_nu,R);
            Append(~rs_nu,r);
            Append(~Us_nu,U);
            Append(~us_nu,u);
        end for;
        PPs_nu_m2_prod:=&*PPs_nu_m2;

        Q,embs,projs:=DirectSum(Rs_nu);
        pr:=map<Algebra(OA) -> Q | x:->&+[embs[i](rs_nu[i](x)) : i in [1..g_nu]], 
                                   y:->CRT(PPs_nu_m2,[projs[i](y)@@rs_nu[i] : i in [1..g_nu]])>;
        pi_Q:=pr(pi_A);
        assert forall{x:x in Generators(Q)|pr(x@@pr) eq x};

        U,U_embs,U_projs:=DirectSum(Us_nu);
        U_pr:=map<Algebra(OA) -> U | x:->&+[U_embs[i](x@@us_nu[i]) : i in [1..g_nu]], 
                                     y:->CRT(PPs_nu_m2 ,[(U_projs[i](y))@us_nu[i] : i in [1..g_nu]])>;
        sigma_U:=hom<U->U | [U.i@@U_pr@qOA_mod_I@sigma@@qOA_mod_I@U_pr : i in [1..Ngens(U)]]>; 
        assert forall{ x : x in Generators(U) | U_pr(x@@U_pr) eq x};

        image_phi:=function(gamma)
            // gamma in US_nu[gnu] = (OA/PP_{nu,gnu}^m2)^*
            // phi does the following two steps
            // 1) gamma :-> beta = (1,...,1,gamma) in U = \prod_i US_nu[i] = OA/\prod_i PP_{nu,i}^m2
            // 2) beta :-> beta*beta^sigma_Q*...*beta^(sigma_Q^(a-1)) in U
            beta:=&+[i lt g_nu select U_embs[i](Zero(Us_nu[i])) else U_embs[i](gamma):i in [1..g_nu]];
            // Action of the Frobenius on U
            img:=(&+[ i eq 1 select beta else sigma_U(Self(i-1)) : i in [1..a] ]); //in U
            assert sigma_U(img) eq img;
            return img;
        end function;
        phi:=hom<Us_nu[g_nu]->U | [ image_phi(Us_nu[g_nu].i) : i in [1..Ngens(Us_nu[g_nu])]] >;
        gammaU:=U_pr(Delta_map(gamma));
        eps_A:=(&+([ i lt g_nu select U_embs[i](Zero(Us_nu[i])) 
                               else gammaU@@phi@U_embs[g_nu] : i in [1..g_nu]]))@@U_pr; // (1,...,1,eps)
        eps_A_inv:=(&+([ i lt g_nu select U_embs[i](Zero(Us_nu[i])) 
                               else -gammaU@@phi@U_embs[g_nu] : i in [1..g_nu]]))@@U_pr; // (1,...,1,eps^-1)
                                   

        eps_A_bar:=bar_onA(eps_A); // (1,...,1,bar(eps),1,...,1)

        p_half:=(&+([i le (g_nu div 2) select embs[i](rs_nu[i](One(A))) 
                                      else embs[i](rs_nu[i](p*One(A))) : i in [1..g_nu]]))@@pr; // (1,...,1,p,...,p)
        alpha_nu:=eps_A_inv*eps_A_bar*p_half; 

        // all asserts are mod p^m
        PPs_nu_m:=[Q^(e_nu*m):Q in PPs_nu];
        assert forall{i:i in [1..g_nu-1]|eps_A-1 in PPs_nu_m[i]};
        assert forall{i:i in [1..g_nu-1]|eps_A_inv-1 in PPs_nu_m[i]};
        assert forall{i:i in [1..g_nu]|eps_A*eps_A_inv-1 in PPs_nu_m[i]};
        assert forall{i:i in [1..g_nu]|i ne (g_nu div 2) select eps_A_bar-1 in PPs_nu_m[i] else true};
        assert forall{i:i in [1..(g_nu div 2)-1]|alpha_nu-1 in PPs_nu_m[i]};
        assert forall{i:i in [(g_nu div 2)+1..g_nu-1]|alpha_nu-p in PPs_nu_m[i]};
        assert alpha_nu-eps_A_bar in PPs_nu_m[g_nu div 2];
        assert alpha_nu-p*eps_A_inv in PPs_nu_m[g_nu];
        assert forall{i:i in [1..g_nu]|X-pi_A in PPs_nu_m[i]} where X:=&*[alpha_nu@qOA_mod_I@(sigma^i)@@qOA_mod_I:i in [0..a-1]];
        isog`AlphaDualAtConjStablePlaceRhoNotId[nu_Hash]:=<m,alpha_nu>;
    end if;
    return isog`AlphaDualAtConjStablePlaceRhoNotId[nu_Hash][2];
end intrinsic;

///////////////////////////////////////////////////////////////////////////////////
///////////////////////////SemilinearOperators/////////////////////////////////////
///////////////////////////////////////////////////////////////////////////////////

intrinsic SemilinearOperatorsWType(isog::IsogenyClassFq,J::AlgEtQIdl,m0::RngIntElt,slopes::MonStgElt)->GrpAb,Map,Map,Map,AlgEtQIdl,RngIntElt,AlgEtQIdl
{Given an isogeny class isog, an ideal J over the maximal order of the DieudonneAlgebra which is F-V-stable for F,V of W-type, and a precision m0, returns Q,q,FQ,VQ where Q is isomorphic to direct sum of (J/p^m0*J)_nu for nu of slope in (0,1) or any --depending whether the argument slope is "(0,1)" or "all"-- q:J->Q is the natural projection and FQ,VQ are the reductions of F,V to Q. Moreover the intrinsic returns also the ideal den_ideal so that Q=J/den_ideal, and m0 and J.}
    if not assigned isog`SemilinearOperatorsWType then
        p:=CharacteristicFiniteField(isog);
        a:=Ilog(p,FiniteField(isog));
        _,_,_,_,A,pi_A,OA,_,WR,A_as_vector_space_over_L_data,OA_as_abelian_group_data:=DieudonneAlgebraCommEndAlg(isog);

        require slopes in {"(0,1)","all"} : "Invalid parameter slopes";
        pps0,pps01,pps1:=PrimesOfSAbove_p(isog,WR);
        nus0,nus01,nus1:=PlacesOfQFAbove_p(isog);
        if slopes eq "(0,1)" then
            pps:=pps01;
            nus:=nus01;
        elif slopes eq "all" then
            pps:=pps0 cat pps01 cat pps1;
            nus:=nus0 cat nus01 cat nus1;
        end if;

        // Need M such that P^M*J c p^(m0+1)J, locally at P, for each P in pps.
        // By looking at the WR-composition series, one deduces that any 
        // M \geq Ilog(Index(WR,P),Index(J,p^(m0+1)*J)) will do.
        size:=(p^(m0+1))^AbsoluteDimension(Algebra(OA)); // size = #J/p^(m0+1)J = (p^(m0+1))^dim_Q(A)
        M:=Max( [ Ilog(Index(WR,P),Index(J,p^(m0+1)*J)) : P in pps] );
        //M1:=M+10; "WARNING: M is forced now from ",M,"to",M1; M:=M1; //for debugging
        PP_M:=(&*pps)^M;
        PP_M_J:=J*PP_M;

        Qm0_1,qm0_1:=Quotient(J,p^(m0+1)*J+PP_M_J);
        den_ideal:=p^m0*J+PP_M_J;
        Qm0,qm0:=Quotient(J,den_ideal);

        pr:=hom< Qm0_1->Qm0 | [ qm0(Qm0_1.i@@qm0_1) : i in [1..Ngens(Qm0_1)]] >;
        assert IsSurjective(pr);
        assert forall{ z : z in ZBasis(J) | pr(qm0_1(z)) eq qm0(z) };
        
        JOA:=OA!!J;
        assert JOA subset OA;
        m1:=m0+1+Valuation(Index(OA,JOA),p);
        //m2:=m1+10; "WARNING: m1 is forced now from ",m1,"to",m2; m1:=m2; //for debugging
        // We have the following inclusions, locally at p: p^m1*OA c p^(m0+1)*J c I c J c OA.
        // This means the approximation of sigma on OA/p^m1*OA will give a well defined sigma on Q=J/I
        QOA,qOA,sigma_QOA:=SigmaOnQuotientOfOA(isog,p^m1*OA);

        PPs:=[];
        alpha_s:=[];
        for nu in nus do
            alpha_nu,PPs_nu:=AlphaWTypeAtPlace(isog,nu,m1);
            Append(~PPs,PPs_nu);
            Append(~alpha_s,alpha_nu);
        end for;
        alpha:=CRT(PPs,alpha_s);
        vprintf AlphaWTypeAtPlace,2 : "\n\talpha_s = %o",StripWhiteSpace(Sprint(PrintSeqAlgEtQElt(alpha_s)));
        vprintf AlphaWTypeAtPlace,2 : "\n\talpha = %o",StripWhiteSpace(Sprint(PrintSeqAlgEtQElt([alpha])[1]));

        FQm0:=hom<Qm0->Qm0 | [ qm0(alpha*(Qm0.i@@qm0@qOA@sigma_QOA@@qOA)) : i in [1..Ngens(Qm0)]]>;
        FQm0_1:=hom<Qm0_1->Qm0_1 | [ qm0_1(alpha*(Qm0_1.i@@qm0_1@qOA@sigma_QOA@@qOA)) : i in [1..Ngens(Qm0_1)]]>;
        assert forall{ x : x in Generators(Qm0_1) | FQm0(pr(x)) eq pr(FQm0_1(x))};
        // in the next assert's, we check that FQm0^a and FQm0_1^a are equal to multiplication by pi_A
        assert forall{ x : x in Generators(Qm0) | (FQm0^a)(x) eq qm0(pi_A*(x@@qm0))};
        assert forall{ x : x in Generators(Qm0_1) | (FQm0_1^a)(x) eq qm0_1(pi_A*(x@@qm0_1))};

        mp:=hom<Qm0_1->Qm0_1 | [ p*(Qm0_1.j) : j in [1..Ngens(Qm0_1)] ]>;
        assert mp eq hom<Qm0_1->Qm0_1 | [ qm0_1(p*(Qm0_1.j)@@qm0_1) : j in [1..Ngens(Qm0_1)] ]>;
        assert Image(mp) subset Image(FQm0_1);

        z_gamma_s:=[];
        for i in [1..Ngens(Qm0)] do
            gamma:=Qm0.i;
            x_gamma:=gamma@@pr;
            z_gamma:=(mp(x_gamma))@@FQm0_1;
            Append(~z_gamma_s,z_gamma);
        end for;
        VQm0:=hom<Qm0->Qm0 | [ pr(z_gamma_s[i]) : i in [1..Ngens(Qm0)] ] >;
        assert forall{ g : g in Generators(Qm0) | FQm0(VQm0(g)) eq p*g };
        assert forall{ g : g in Generators(Qm0) | VQm0(FQm0(g)) eq p*g };

        // We check semilinearity for F, V: F*x = sigma(x)*F and x*V=V*sigma(x)  forall x in L?
        // It suffices to check if for powers of zz in OA.
        E:=DeligneAlgebra(isog);
        _,_,_,mAW_zbOE:=Explode(A_as_vector_space_over_L_data);
        W:=Codomain(mAW_zbOE);
        FOA,fOA,_:=Explode(OA_as_abelian_group_data);
        _,F,_,LL,LLtoL,imgs_zz:=Explode(A`sigma_fin_prec);
        // - We construct the embedding F=ZZ[zz] -> OA=FOA induced by zz:->sum_i zz*zi 
        //   where zi is the image of a ZBasis of OA in FOA
        FtoFOA:=map<F->FOA|x:->fOA((W![ LLtoL(LL!Eltseq(x)):i in [1..AbsoluteDimension(E)]])@@mAW_zbOE)>; 
        powers_zz_diagonally_inOA_via_zbOE:=[ (FtoFOA(z))@@fOA : z in imgs_zz ];
        for z in powers_zz_diagonally_inOA_via_zbOE do
            sigma_z:=z@qOA@sigma_QOA@@qOA;
            z_action_Qm0:=hom<Qm0->Qm0 | [ qm0(z*(Qm0.i@@qm0)) : i in [1..Ngens(Qm0)] ]>;
            sigma_z_action_Qm0:=hom<Qm0->Qm0 | [ qm0(sigma_z*(Qm0.i@@qm0)) : i in [1..Ngens(Qm0)] ]>;
            assert forall{i:i in [1..Ngens(Qm0)]|FQm0(z_action_Qm0(Qm0.i)) eq sigma_z_action_Qm0(FQm0(Qm0.i))};
            assert forall{i:i in [1..Ngens(Qm0)]|z_action_Qm0(VQm0(Qm0.i)) eq VQm0(sigma_z_action_Qm0(Qm0.i))};
        end for;
        isog`SemilinearOperatorsWType:=<Qm0,qm0,FQm0,VQm0,den_ideal,m0,J,slopes>;
    end if;
    return Explode(isog`SemilinearOperatorsWType);
end intrinsic;

intrinsic SemilinearOperatorsDualComp(isog::IsogenyClassFq,J::AlgEtQIdl,m0::RngIntElt)->GrpAb,Map,Map,Map,AlgEtQIdl,RngIntElt,AlgEtQIdl
{Given an isogeny class isog, an ideal J over the maximal order of the DieudonneAlgebra which is F-V-stable for F,V of XXXX //TODO update this description
, and a precision m0, returns Qm0,qm0,FQm0,VQm0 where Qm0 is isomorphic to direct sum of (J/p^m0*J)_nu where nu runs over all places above p, qm0:J->Qm0 is the natural projection and FQm0,VQm0 are the reductions of F,V to Qm0. Moreover the intrinsic returns also the ideal den_ideal so that Qm0=J/den_ideal, and m0 and J.}
    if not assigned isog`SemilinearOperatorsDualComp then
        p:=CharacteristicFiniteField(isog);
        a:=Ilog(p,FiniteField(isog));
        _,_,_,_,A,pi_A,OA,_,_,A_as_vector_space_over_L_data,OA_as_abelian_group_data:=DieudonneAlgebraCommEndAlg(isog);
        bar_onA:=BarOnDieudonneAlgebra(isog);

        // Quotients
        Qm0_1,qm0_1:=Quotient(J,p^(m0+1)*J);
        den_ideal:=p^m0*J;
        Qm0,qm0:=Quotient(J,den_ideal);
        pr:=hom< Qm0_1->Qm0 | [ qm0(Qm0_1.i@@qm0_1) : i in [1..Ngens(Qm0_1)]] >;
        assert IsSurjective(pr);
        assert forall{ z : z in ZBasis(J) | pr(qm0_1(z)) eq qm0(z) };
       
        JOA:=OA!!J;
        assert JOA subset OA;
       
        // We divide nus in 3 categories, and construct alpha_nu, delta_nu according to the following recepies:
        conj_pairs,rho_id,rho_notid:=SortPlacesOfQFAbove_p(isog);
        // for <nu,nub> in conj_pairs, that is, nub=bar(nu):
        //      - pick one place in the pair (nu,bar(nu)), which it will be called of W-type.
        //      - store this info in an attribute of nu and of bar(nu), since it is needed to compute
        //        the Ms with maximal End which are F,V-stable.
        //      - Then we want alpha_nu = (1,...,1,u_nu) and alpha_{bar(nu)}=p/bar(alpha_nu) where
        //        N_{LE_nu/E_nu}(u_nu)=pi_nu, i.e. alpha_nu is of W-type.
        //      - Our method computes alpha_nu in OA, but then alpha_{bar(nu)} won't be integral.
        //      - We use the intrinisc AlphaDualAtNonConjStablePlace which returns approximations at 
        //        precision m2 of alpha_nu of W-type and of the integral element q/alpha_nu.
        //      - Then we 'divide' the latter by p^(a-1) by taking a preimage via the multiplication by p^(a-1)-map
        //        and apply the bar_onA to obtain the multiplication-by-alpha_bar(nu) at precision m0+1, as 
        //        required to compute FQm0_1 on the bar(nu)-component.
        //      - For to be well defined, we set m2:=(m0+1)+(a-1)=m0+a;
        //      - For this case, we can set delta_nu=delta_bar(nu)=1.
        //
        // for nu in rho_id, that is, nu=bar(nu) and bar_onA inducing the identity on places of A above nu:       
        //      - We take alpha_nu=(1,...,1,u_nu) of W-type.
        //      - We take delta_nu=delta_1*(1,1/p,...,1/p^(g-1)), where delta_1 is a totally real unit satisfying
        //        tau(delta_1)/delta_1=u_nu*bar(u_nu)/p^g.
        //      - We need to compute delta_nu at precision high enough so that the ideal delta*W_R is correctly
        //        computed. Note that delta_nu^-1 is integral and in the ideal p^(g-1)*OA.
        //      - So we need to compute delta_nu^-1 and hence also alpha_nu at precision m0+1)+(g-1)=m0+g.
        //      - We designed the intrinsic AlphaDualAtConjStablePlaceRhoId which returns alpha_nu, delta_nu^-1.
        //
        // for nu in rho_notid, that is, nu=bar(nu) and bar_onA inducing a permutation of order 2:       
        //      - We take delta_nu=1;
        //      - We take alpha_nu=(1,..,1,bar(eps),p,...,p,p/eps) where N_{LE_nu/E_nu}(eps)=gamma for
        //        gamma satisfying bar(gamma)/gamma=pi_nu/p^(a/2).
        //      - We designed the intrinsic AlphaDualAtConjStablePlaceRhoNotId for this purpose.

        PPs:=AssociativeArray(); // PPs[nu]:=(prod of primes of A above nu)^(ramif of any of these)
        PPs_m0:=AssociativeArray(); // PPs[nu]:=(prod of primes of A above nu)^(m0+ramif of any of these)
        PPs_m0_1:=AssociativeArray(); // PPs[nu]:=(prod of primes of A above nu)^(m0+1+ramif of any of these)
        nus:=&cat[[pair[1],pair[2]]:pair in conj_pairs] cat rho_id cat rho_notid;
        Hnus:=[myHash(nu):nu in nus];
        for nu in nus do
            e_nu:=RamificationIndex(nu);
            PP:=PlacesOfDieudonneAlgebraAbovePlaceOfQF(isog,nu);
            PP:=(&*PP)^e_nu;
            PPs[myHash(nu)]:=PP;
            PPs_m0[myHash(nu)]:=PP^m0;
            PPs_m0_1[myHash(nu)]:=PP^(m0+1);
        end for;
        delta_inv_nus:=AssociativeArray();
        images_gens_Qm0:=AssociativeArray();
        images_gens_Qm0_1:=AssociativeArray();
        m1:=m0+1+Valuation(Index(OA,JOA),p);
        // We have the following inclusions, locally at p: p^m1*OA c p^(m0+1)*J c I c J c OA.

        // We set the precisions at which we will work later.
        // We always multiply the exponent first by the ramification indices, that is, the precisions
        // determine the power of p we are working modulo with.
        m_conj_pairs:=m1+a; // We need to invert p^(a-1). //FIXME it seems that m1+a-1 does not suffice. Not clear.
        m_rho_id:=m0+1+a;   // My diagram says that m0+1+g_nu should suffice, but 
                            // I want to make it independent of nu.
        m_rho_not_id:=m0+1;

        m2:=#conj_pairs eq 0 select m1 else m_conj_pairs; //for sigma
        m3:=#conj_pairs eq 0 select m0+1 else m_conj_pairs; //for the CRTs
        // Strictly speaking some of the CRTs below could work with lower precision. But the hardest part is to
        // compute CRT_data which is cached and resued for all calls. So we do it only once at the highest precision
        // needed.
        QOA,qOA,sigma_QOA:=SigmaOnQuotientOfOA(isog,p^m2*OA);
        PPs_m3:=[PPs[Hmu]^m3:Hmu in Hnus];
        for pair in conj_pairs do
            nu:=pair[1];
            nub:=pair[2];
            Hnu:=myHash(nu);
            Hnub:=myHash(nub);
            delta_inv_nus[Hnu]:=One(A);
            delta_inv_nus[Hnub]:=One(A);
            alpha,q_alpha:=AlphaDualAtNonConjStablePlace(isog,nu,m_conj_pairs);
            // Property (*) (alpha*bar(alpha)*delta = p*sigma(delta) and delta=bar(delta)) at nu and bar(nu),
            // where delta=1. At nu it reads alpha_nu*bar(alpha_nub)=p, where alpha_nub=bar(q_alpha)/p^(a-1)
            // is the alpha at bar(nu) constructed below and q_alpha=q/alpha_nu. So it is equivalent to
            // alpha_nu*q_alpha=q modulo p^(m0+1+a-1) locally at nu, that is, modulo p^(m0+1) after the division
            // by p^(a-1). At bar(nu) it is the conjugate of the same equation. Note that alpha and q_alpha are
            // correct only at nu, so we use the ideal PPs[nu]^k, which is p^k locally at nu and 1 elsewhere.
            assert2 alpha*q_alpha-p^a in PPs[Hnu]^(m0+a);
            q_alpha_b:=bar_onA(q_alpha);
            // alpha and q_alpha are computed correctly at nu, but can be non-zero at mu!=nu.
            // The following CRTs solve this problem. Without it, mult^-1 and Js_toJ could trigger issues.
            alpha:=CRT(PPs_m3,[Hmu eq Hnu select alpha else Zero(A):Hmu in Hnus]);
            q_alpha_b:=CRT(PPs_m3,[Hmu eq Hnub select q_alpha_b else Zero(A):Hmu in Hnus]);
            images_gens_Qm0[Hnu]:=[alpha*(Qm0.i@@qm0@qOA@sigma_QOA@@qOA) : i in [1..Ngens(Qm0)]];
            images_gens_Qm0_1[Hnu]:=[alpha*(Qm0_1.i@@qm0_1@qOA@sigma_QOA@@qOA): i in [1..Ngens(Qm0_1)]];
            assert forall{g:g in images_gens_Qm0[Hnu]|g in J};
            assert forall{g:g in images_gens_Qm0_1[Hnu]|g in J};
            // now we divide by p^(a-1) by taking a preimage
            S,s:=Quotient((p^-(a-1))*OA,p^(m_conj_pairs-(a-1))*OA); 
            T,t:=ResidueRing(OA,p^m_conj_pairs*OA); 
            mult:=iso<S->T|[((S.i@@s)*(p^(a-1)))@t:i in [1..Ngens(S)]]>;
            image_qq:=function(g,qq)
            // qq can be either qm0 or qm0_1
                gg:=(q_alpha_b*(g@@qq@qOA@sigma_QOA@@qOA))@t@@mult@@s;
                // mult^-1 is mod (pOA)^m_conj_pairs, so I need to do a further CRT to isolate the nub component.
                // For simplicity we just do the CRT mod p^m_3 also when working mod p^m0 or p^m0+1, 
                // since the corresponding CRT-data has already been computed.
                gg:=CRT(PPs_m3,[mu eq nub select gg else Zero(A):mu in nus]);
                return gg;
            end function;
            images_gens_Qm0[Hnub]:=[image_qq(Qm0.i,qm0) : i in [1..Ngens(Qm0)]];
            images_gens_Qm0_1[Hnub]:=[image_qq(Qm0_1.i,qm0_1) : i in [1..Ngens(Qm0_1)]];
            assert forall{g:g in images_gens_Qm0[Hnub]|g in J};
            assert forall{g:g in images_gens_Qm0_1[Hnub]|g in J};
        end for;
        QOA,qOA,sigma_QOA:=SigmaOnQuotientOfOA(isog,p^m2*OA);
        for nu in rho_id do
            Hnu:=myHash(nu);
            g_nu:=GCD(Ilog(CharacteristicFiniteField(isog),FiniteField(isog)),InertiaDegree(nu));
            alpha,delta_inv:=AlphaDualAtConjStablePlaceRhoId(isog,nu,m_rho_id);
            // alpha is computed correctly at nu, but can be non-zero at mu!=nu.
            // The following CRT solve this problem. Without it, Js_toJ could trigger issues.
            alpha:=CRT(PPs_m3,[Hmu eq Hnu select alpha else Zero(A):Hmu in Hnus]);
            // Property (*) at nu: delta=bar(delta) and alpha*bar(alpha)*delta = p*sigma(delta).
            // In terms of delta_inv=delta^-1 the second one reads alpha*bar(alpha)*sigma(delta_inv) = p*delta_inv.
            // We check both modulo PPs_m0_1[nu], that is, modulo p^(m0+1) locally at nu, the precision at
            // which F is computed. Since nu=bar(nu), and sigma maps each place of A above nu to a place above nu,
            // the components at nu of both sides depend only on the components at nu of alpha and delta_inv.
            assert2 bar_onA(delta_inv)-delta_inv in PPs_m0_1[Hnu];
            assert2 alpha*bar_onA(alpha)*(delta_inv@qOA@sigma_QOA@@qOA)-p*delta_inv in PPs_m0_1[Hnu];
            delta_inv_nus[Hnu]:=delta_inv;
            images_gens_Qm0[Hnu]:=[alpha*(Qm0.i@@qm0@qOA@sigma_QOA@@qOA) : i in [1..Ngens(Qm0)]];
            images_gens_Qm0_1[Hnu]:=[alpha*(Qm0_1.i@@qm0_1@qOA@sigma_QOA@@qOA): i in [1..Ngens(Qm0_1)]];
            assert forall{g:g in images_gens_Qm0[Hnu]|g in J};
            assert forall{g:g in images_gens_Qm0_1[Hnu]|g in J};
        end for;
        for nu in rho_notid do
            Hnu:=myHash(nu);
            alpha:=AlphaDualAtConjStablePlaceRhoNotId(isog,nu,m_rho_not_id);
            // alpha is computed correctly at nu, but can be non-zero at mu!=nu.
            // The following CRT solve this problem. Without it, Js_toJ could trigger issues.
            alpha:=CRT(PPs_m3,[Hmu eq Hnu select alpha else Zero(A):Hmu in Hnus]);
            // Property (*) at nu, where delta=1: alpha*bar(alpha)=p, modulo p^(m0+1) locally at nu.
            assert2 alpha*bar_onA(alpha)-p in PPs_m0_1[Hnu];
            delta_inv_nus[Hnu]:=One(A);
            images_gens_Qm0[Hnu]:=[alpha*(Qm0.i@@qm0@qOA@sigma_QOA@@qOA) : i in [1..Ngens(Qm0)]];
            images_gens_Qm0_1[Hnu]:=[alpha*(Qm0_1.i@@qm0_1@qOA@sigma_QOA@@qOA): i in [1..Ngens(Qm0_1)]];
            assert forall{g:g in images_gens_Qm0[Hnu]|g in J};
            assert forall{g:g in images_gens_Qm0_1[Hnu]|g in J};
        end for;
        delta_inv:=CRT([PPs_m0_1[Hmu]^a:Hmu in Hnus],[delta_inv_nus[Hmu]:Hmu in Hnus]);
        // F is glued from its components at the places nu: for each generator of Qm0 we need an
        // element of JOA which is congruent to images_gens_Qm0[nu][i] modulo PPs_m0[nu]*JOA, for every
        // nu (and similarly for Qm0_1, with PPs_m0_1). The ideals I_nu=PPs_m0[nu] of OA are pairwise
        // coprime. Let e_nu in OA be the idempotents of the Chinese remainder theorem, that is,
        // e_nu = 1 mod I_nu and e_nu = 0 mod I_mu for mu ne nu. For a_nu in JOA, the element
        // x = sum_mu e_mu*a_mu satisfies, for every nu,
        //      x - a_nu = (e_nu-1)*a_nu + sum_{mu ne nu} e_mu*a_mu, which is in I_nu*JOA,
        // since e_nu-1 and the e_mu with mu ne nu are in I_nu. This determines x modulo the product
        // of the I_nu*JOA, which is what F needs.
        glue_at_places:=function(Is)
        // Given a sequence Is of pairwise coprime integral OA-ideals, returns a function which sends a
        // sequence as of elements of JOA, one for each ideal, to an element x of JOA such that x-as[i]
        // is in Is[i]*JOA for every i.
            N:=#Is;
            _,Ss_S:=ChineseRemainderTheoremFunctions(Is); // from AlgEt: the inverse map OA^N -> OA
            es:=[ Ss_S([ i eq j select One(A) else Zero(A) : i in [1..N] ]) : j in [1..N] ];
            return func< as | &+[ es[j]*as[j] : j in [1..N] ] >;
        end function;
        Jnus_J:=glue_at_places([PPs_m0[Hmu]:Hmu in Hnus]); // precision m0
        FQm0:=hom<Qm0->Qm0| [qm0(Jnus_J([images_gens_Qm0[Hmu][i]:Hmu in Hnus])) : i in [1..Ngens(Qm0)] ]>;
        Jnus_J:=glue_at_places([PPs_m0_1[Hmu]:Hmu in Hnus]); // precision m0+1
        FQm0_1:=hom<Qm0_1->Qm0_1| [qm0_1(Jnus_J([images_gens_Qm0_1[Hmu][i]:Hmu in Hnus])) : i in [1..Ngens(Qm0_1)] ]>;
        assert forall{ x : x in Generators(Qm0_1) | FQm0(pr(x)) eq pr(FQm0_1(x))};
        // in the next assert's, we check that FQm0^a and FQm0_1^a are equal to multiplication by pi_A
        assert forall{ x : x in Generators(Qm0) | (FQm0^a)(x) eq qm0(pi_A*(x@@qm0))};
        assert forall{ x : x in Generators(Qm0_1) | (FQm0_1^a)(x) eq qm0_1(pi_A*(x@@qm0_1))};

        mp:=hom<Qm0_1->Qm0_1 | [ p*(Qm0_1.j) : j in [1..Ngens(Qm0_1)] ]>;
        assert mp eq hom<Qm0_1->Qm0_1 | [ qm0_1(p*(Qm0_1.j)@@qm0_1) : j in [1..Ngens(Qm0_1)] ]>;
        assert Image(mp) subset Image(FQm0_1);

        z_gamma_s:=[];
        for i in [1..Ngens(Qm0)] do
            gamma:=Qm0.i;
            x_gamma:=gamma@@pr;
            z_gamma:=(mp(x_gamma))@@FQm0_1;
            Append(~z_gamma_s,z_gamma);
        end for;
        VQm0:=hom<Qm0->Qm0 | [ pr(z_gamma_s[i]) : i in [1..Ngens(Qm0)] ] >;
        assert forall{ g : g in Generators(Qm0) | FQm0(VQm0(g)) eq p*g };
        assert forall{ g : g in Generators(Qm0) | VQm0(FQm0(g)) eq p*g };

        // We check semilinearity for F, V: F*x = sigma(x)*F and x*V=V*sigma(x)  forall x in L?
        // It suffices to check if for powers of zz in OA.
        E:=DeligneAlgebra(isog);
        _,_,_,mAW_zbOE:=Explode(A_as_vector_space_over_L_data);
        W:=Codomain(mAW_zbOE);
        FOA,fOA,_:=Explode(OA_as_abelian_group_data);
        _,F,_,LL,LLtoL,imgs_zz:=Explode(A`sigma_fin_prec);
        // - We construct the embedding F=ZZ[zz] -> OA=FOA induced by zz:->sum_i zz*zi 
        //   where zi is the image of a ZBasis of OA in FOA
        FtoFOA:=map<F->FOA|x:->fOA((W![ LLtoL(LL!Eltseq(x)):i in [1..AbsoluteDimension(E)]])@@mAW_zbOE)>; 
        powers_zz_diagonally_inOA_via_zbOE:=[ (FtoFOA(z))@@fOA : z in imgs_zz ];
        for z in powers_zz_diagonally_inOA_via_zbOE do
            sigma_z:=z@qOA@sigma_QOA@@qOA;
            z_action_Qm0:=hom<Qm0->Qm0 | [ qm0(z*(Qm0.i@@qm0)) : i in [1..Ngens(Qm0)] ]>;
            sigma_z_action_Qm0:=hom<Qm0->Qm0 | [ qm0(sigma_z*(Qm0.i@@qm0)) : i in [1..Ngens(Qm0)] ]>;
            assert forall{i:i in [1..Ngens(Qm0)]|FQm0(z_action_Qm0(Qm0.i)) eq sigma_z_action_Qm0(FQm0(Qm0.i))};
            assert forall{i:i in [1..Ngens(Qm0)]|z_action_Qm0(VQm0(Qm0.i)) eq VQm0(sigma_z_action_Qm0(Qm0.i))};
        end for;
        isog`delta_inv:=delta_inv;
        isog`SemilinearOperatorsDualComp:=<Qm0,qm0,FQm0,VQm0,den_ideal,m0,J>;
    end if;
    return Explode(isog`SemilinearOperatorsDualComp);
end intrinsic;

intrinsic SemilinearOperators(isog::IsogenyClassFq)->GrpAb,Map,Map,Map,AlgEtQIdl,RngIntElt,AlgEtQIdl,MonStgElt
{Returns the attribute SemilinearOperatorsWType of the isogeny class.}
    require assigned isog`SemilinearOperatorsWType xor assigned isog`SemilinearOperatorsDualComp : "Run first IsomorphismClassesDieudonneModules(isog)";
    if assigned isog`SemilinearOperatorsWType then
        output:=isog`SemilinearOperatorsWType;
    else 
        output:=isog`SemilinearOperatorsDualComp;
    end if;
    return Explode(output);
end intrinsic;

/*
    // TEST Dual approach
    //////////////////////
    // large data set
    //////////////////////
    
    PP<x>:=PolynomialRing(Integers());
    SetAssertions(2);
    AttachSpec("depends.spec");
    AttachSpec("spec");
    all:=Split(Read("~/IsomClAbVarFqCommEndAlg/tests/weil_poly_sq_not_prime-ord-almord.txt"));
    m0:=10;
    for s in all do
        try
            cc:=[StringToInteger(c):c in Split(s,"[,]")];
            g:=(#cc-1) div 2;
            q:=Round(cc[1]^(1/g));
            _,p,a:=IsPrimePower(q);
            if a lt 4 then
                h:=PP!cc;
                ccs:=StripWhiteSpace(Sprint(cc));
                isog:=IsogenyClass(h);
                conj_pairs,rho_id,rho_notid:=SortPlacesOfQFAbove_p(isog);
                printf "%o,%o,%o\ta=%o\t[OA:JOA]=",#conj_pairs,#rho_id,#rho_notid,a;
                for exps in ExponentsDual(isog) do
                    plE0,plE01,plE1:=PlacesOfQFAbove_p(isog);
                    plE:=plE0 cat plE01 cat plE1;
                    plA:=&cat[PlacesOfDieudonneAlgebraSortedBySigmaAbovePlaceOfQF(isog,nu):nu in plE];
                    assert #plA eq #exps;
                    JOA:=&*[ plA[i]^exps[i] : i in [1..#exps] ]; 
                    _,_,_,_,_,_,OA,_,WR:=DieudonneAlgebraCommEndAlg(isog);
                    assert JOA subset OA;
                    ind:=Index(OA,JOA);
                    test,n:=IsPowerOf(ind,p);
                    assert test;
                    J:=WR!!JOA;
                    ZBasisLLL(J);
                    printf "%o^%o ",p,n;
                    _:=SemilinearOperatorsDualComp(isog,J,m0);
                end for;
                printf "%o OK\n",ccs;
            end if;
        catch e
            printf "%o %o ERROR\n",e`Position,ccs;
        end try;
    end for;

    //////////////////////
    // Selected ones, giving ERROR
    //////////////////////

    PP<x>:=PolynomialRing(Integers());
    SetAssertions(2);
    AttachSpec("depends.spec");
    AttachSpec("spec");
    m0:=10;
    all:=[
          [15625,-9375,3125,-725,125,-15,1],   // 1,0,0 FIXED, 788 not always occurring
          [81,0,-9,0,1],                       // 0,0,1 
          [15625,-10000,3500,-825,140,-16,1],  // 1,0,1 
          [15625,-10625,3750,-875,150,-17,1],  // 2,0,0 
          [15625,-8750,2500,-525,100,-14,1]   // 2,0,0 
         ]; 
    for cc in all do
        try
            g:=(#cc-1) div 2;
            q:=Round(cc[1]^(1/g));
            _,p,a:=IsPrimePower(q);
            if a lt 4 then
                h:=PP!cc;
                ccs:=StripWhiteSpace(Sprint(cc));
                isog:=IsogenyClass(h);
                conj_pairs,rho_id,rho_notid:=SortPlacesOfQFAbove_p(isog);
                printf "%o,%o,%o\ta=%o\t[OA:JOA]=",#conj_pairs,#rho_id,#rho_notid,a;
                for exps in ExponentsDual(isog) do
                    plE0,plE01,plE1:=PlacesOfQFAbove_p(isog);
                    plE:=plE0 cat plE01 cat plE1;
                    plA:=&cat[PlacesOfDieudonneAlgebraSortedBySigmaAbovePlaceOfQF(isog,nu):nu in plE];
                    assert #plA eq #exps;
                    JOA:=&*[ plA[i]^exps[i] : i in [1..#exps] ]; 
                    _,_,_,_,_,_,OA,_,WR:=DieudonneAlgebraCommEndAlg(isog);
                    assert JOA subset OA;
                    ind:=Index(OA,JOA);
                    test,n:=IsPowerOf(ind,p);
                    assert test;
                    J:=WR!!JOA;
                    ZBasisLLL(J);
                    printf "%o^%o ",p,n;
                    _:=SemilinearOperatorsDualComp(isog,J,m0);
                end for;
                printf "%o OK\n",ccs;
            end if;
        catch e
            printf "%o %o ERROR\n",e`Position,ccs;
        end try;
    end for;

*/

/* TESTS

    printf "### Testing SemilinearOperators:";
    //AttachSpec("depends.spec"); AttachSpec("spec");
    SetAssertions(2);
    PP<x>:=PolynomialRing(Integers());
    // The first two classes are among those of the bug fixed in 4d69d77: the exponent M was too small, so V
    // was not well defined on the quotient Q=J/dJ, and the asserts of SemilinearOperatorsWType (V(F(x)) = p*x
    // and the semilinearity of V, at assertion level 2) failed. The last one is 3.4.a_ad_c, which has parts
    // of slope 0 and 1. Here we check also, on the generators of Q, that V(F(x)) = F(V(x)) = p*x.
    for h in [ x^4+16, x^4+2*x^3+8*x^2+8*x+16, x^6-3*x^4+2*x^3-12*x^2+64 ] do
        for slopes in ["(0,1)","all"] do
            // a new isogeny class for each method: the semilinear operators are stored in it
            isog:=IsogenyClass(h);
            p:=CharacteristicFiniteField(isog);
            _:=IsomorphismClassesDieudonneModulesCommEndAlg(isog,slopes); // computes the operators
            Q,qm,F,V,dJ,_,J:=SemilinearOperators(isog);
            assert #Q eq #Quotient(J,dJ);
            assert Ngens(Q) gt 0;
            assert forall{ i : i in [1..Ngens(Q)] | V(F(Q.i)) eq p*Q.i and F(V(Q.i)) eq p*Q.i };
            printf ".";
        end for;
    end for;
    // The operators of SemilinearOperatorsDualComp, used when dual is true. F is glued from its components
    // at the places above p with the idempotents of the Chinese remainder theorem (before 2026-12-14, with
    // ChineseRemainderTheoremFunctions(J,Is) of the removed file CRT_expansion.m: on the classes of
    // tests/test_Pols.m both gave the same F, V and duals). The numbers of classes are regression values,
    // computed with this package on 2026-12-14 (commit 441be9c): there is no independent count of them.
    for pair in [ <x^4-x^3+12*x^2-9*x+81,15>, <x^4-2*x^3+18*x^2-18*x+81,20>, <x^4-4*x^2+16,6> ] do
        h,n:=Explode(pair);
        isog:=IsogenyClass(h);
        p:=CharacteristicFiniteField(isog);
        dms:=IsomorphismClassesDieudonneModulesCommEndAlg(isog,"all" : dual:=true); // computes the operators
        assert #IsomorphismClassesCommEndAlg(isog : dual:=true) eq n;
        Q,qm,F,V,dJ,_,J:=SemilinearOperators(isog);
        assert #Q eq #Quotient(J,dJ);
        assert Ngens(Q) gt 0;
        assert forall{ i : i in [1..Ngens(Q)] | V(F(Q.i)) eq p*Q.i and F(V(Q.i)) eq p*Q.i };
        // the Dieudonne modules are F,V-stable in Q
        for M in dms do
            MQ:=sub< Q | [ qm(z) : z in ZBasis(M) ] >;
            assert forall{ g : g in Generators(MQ) | F(g) in MQ and V(g) in MQ };
        end for;
        printf ".";
    end for;
    // The caches of AlphaWTypeAtPlace, AlphaDualAtNonConjStablePlace and AlphaDualAtConjStablePlaceRhoNotId
    // honour the precision: a call at precision m+3 after one at precision m returns elements that are correct
    // modulo the (m+3)-th power of the places above nu, and a later call at precision m returns the same
    // elements. Before 2026-12-17 the second call returned the elements of precision m. The class
    // x^6-3*x^4+2*x^3-12*x^2+64 over F_4 has places of the three kinds.
    isog:=IsogenyClass(x^6-3*x^4+2*x^3-12*x^2+64);
    p:=CharacteristicFiniteField(isog);
    q:=FiniteField(isog);
    a:=Ilog(p,q);
    _,_,_,_,A,pi_A:=DieudonneAlgebraCommEndAlg(isog);
    bar_onA:=BarOnDieudonneAlgebra(isog);
    conj_pairs,_,rho_notid:=SortPlacesOfQFAbove_p(isog);
    assert #conj_pairs gt 0 and #rho_notid gt 0;
    m:=2;
    _,qOA,sigma:=SigmaOnQuotientOfOA(isog,p^(m+4)*MaximalOrder(A));
    Nsigma:=func< z | &*[ z@qOA@(sigma^i)@@qOA : i in [0..a-1] ] >; // the sigma-norm, modulo p^(m+4)
    PPs_prod:=func< nu | &*[ P^(RamificationIndex(nu)*(m+3)) :
                                                P in PlacesOfDieudonneAlgebraSortedBySigmaAbovePlaceOfQF(isog,nu) ] >;
    nus0,nus01,nus1:=PlacesOfQFAbove_p(isog);
    for nu in nus0 cat nus01 cat nus1 do
        _:=AlphaWTypeAtPlace(isog,nu,m);
        alpha,I:=AlphaWTypeAtPlace(isog,nu,m+3);
        assert I eq PPs_prod(nu) and Nsigma(alpha)-pi_A in I;
        alpha2,I2:=AlphaWTypeAtPlace(isog,nu,m);
        assert alpha2 eq alpha and I2 eq I;
    end for;
    for pair in conj_pairs do
        nu:=pair[1];
        _:=AlphaDualAtNonConjStablePlace(isog,nu,m);
        alpha,q_alpha:=AlphaDualAtNonConjStablePlace(isog,nu,m+3);
        I:=PPs_prod(nu);
        assert alpha*q_alpha-q in I and Nsigma(alpha)-pi_A in I;
        alpha2,q_alpha2:=AlphaDualAtNonConjStablePlace(isog,nu,m);
        assert alpha2 eq alpha and q_alpha2 eq q_alpha;
    end for;
    for nu in rho_notid do
        _:=AlphaDualAtConjStablePlaceRhoNotId(isog,nu,m);
        alpha:=AlphaDualAtConjStablePlaceRhoNotId(isog,nu,m+3);
        I:=PPs_prod(nu);
        // the sigma-norm is pi, and Property (*) with delta=1 reads alpha*bar(alpha)=p
        assert Nsigma(alpha)-pi_A in I and alpha*bar_onA(alpha)-p in I;
        assert AlphaDualAtConjStablePlaceRhoNotId(isog,nu,m) eq alpha;
    end for;
    printf ".";
    // AlphaDualAtConjStablePlaceRhoId at a place nu=bar(nu) at which bar fixes the places of A above nu, with
    // g_nu=2 and a/g_nu=3: x^4+8*x^3+64*x^2+512*x+4096 over F_64, where pi=8*zeta_5 and 2 is inert in Q(zeta_5),
    // so that f_nu=4 and g_nu=gcd(6,4)=2. Property (*), alpha*bar(alpha)*sigma(delta^-1)=p*delta^-1, and
    // bar(delta)=delta must hold at both places above nu. Before 2026-12-17 the component of delta^-1 at
    // PPs[1] was the residue there of an arbitrary lift of the solution at PPs[2], and the check below failed
    // at both places.
    // At assertion level 1: at level 2 the test takes minutes instead of seconds (A has dimension 24).
    SetAssertions(1);
    isog:=IsogenyClass(x^4+8*x^3+64*x^2+512*x+4096);
    p:=CharacteristicFiniteField(isog);
    a:=Ilog(p,FiniteField(isog));
    _,_,_,_,A:=DieudonneAlgebraCommEndAlg(isog);
    bar_onA:=BarOnDieudonneAlgebra(isog);
    _,rho_id,_:=SortPlacesOfQFAbove_p(isog);
    assert #rho_id eq 1;
    nu:=rho_id[1];
    g_nu:=GCD(a,InertiaDegree(nu));
    assert g_nu eq 2 and a div g_nu eq 3;
    m:=a+g_nu+2; // the precision at which AdmissibleCMType.m asks for alpha and delta
    _,qOA,sigma:=SigmaOnQuotientOfOA(isog,p^m*MaximalOrder(A));
    alpha,delta_inv:=AlphaDualAtConjStablePlaceRhoId(isog,nu,m);
    for P in PlacesOfDieudonneAlgebraSortedBySigmaAbovePlaceOfQF(isog,nu) do
        Pm:=P^(RamificationIndex(nu)*m);
        assert alpha*bar_onA(alpha)*(delta_inv@qOA@sigma@@qOA)-p*delta_inv in Pm;
        assert bar_onA(delta_inv)-delta_inv in Pm;
    end for;
    printf ".";
    // AlphaDualAtConjStablePlaceRhoId computes alpha and delta from scratch only at the precision a+g_nu+2 of the
    // local signs, and a call at a larger precision lifts them by Newton iteration. The lifted elements satisfy
    // the sigma-norm condition, Property (*) and bar(delta)=delta at the larger precision, and are congruent to
    // the elements of the first call at relative level 1 at every place above nu, that is, they have the same
    // valuations and, after the divisions made by the local signs, the same residues. A later call at the
    // smaller precision returns the lifted elements. The classes: the one above over F_64 (p=2, g_nu=2,
    // a/g_nu=3), and x^4-9*x^3+54*x^2-243*x+729 over F_27, with two ramified places with g_nu=1 and a/g_nu=3=p,
    // so that the element theta of trace 1 is not 1/3, and for which the admissible CM-types depended on the
    // precision of the first computation before 2026-12-17 (see the tests of AdmissibleCMType.m).
    for h in [ x^4+8*x^3+64*x^2+512*x+4096, x^4-9*x^3+54*x^2-243*x+729 ] do
        isog:=IsogenyClass(h);
        p:=CharacteristicFiniteField(isog);
        a:=Ilog(p,FiniteField(isog));
        _,_,_,_,A,pi_A:=DieudonneAlgebraCommEndAlg(isog);
        bar_onA:=BarOnDieudonneAlgebra(isog);
        _,rho_id,_:=SortPlacesOfQFAbove_p(isog);
        assert #rho_id gt 0;
        for nu in rho_id do
            g_nu:=GCD(a,InertiaDegree(nu));
            e_nu:=RamificationIndex(nu);
            m_b:=a+g_nu+2;
            m:=m_b+3;
            alpha_b,delta_inv_b:=AlphaDualAtConjStablePlaceRhoId(isog,nu,m_b);
            alpha,delta_inv:=AlphaDualAtConjStablePlaceRhoId(isog,nu,m);
            _,qOA,sigma:=SigmaOnQuotientOfOA(isog,p^(m+g_nu)*MaximalOrder(A));
            Nsigma_alpha:=&*[ alpha@qOA@(sigma^i)@@qOA : i in [0..a-1] ];
            for P in PlacesOfDieudonneAlgebraSortedBySigmaAbovePlaceOfQF(isog,nu) do
                assert Nsigma_alpha-pi_A in P^(e_nu*(m+g_nu));
                Pm:=P^(e_nu*m);
                assert alpha*bar_onA(alpha)*(delta_inv@qOA@sigma@@qOA)-p*delta_inv in Pm;
                assert bar_onA(delta_inv)-delta_inv in Pm;
                assert alpha-alpha_b in P^(Valuation(alpha_b,P)+1);
                assert delta_inv-delta_inv_b in P^(Valuation(delta_inv_b,P)+1);
            end for;
            alpha2,delta_inv2:=AlphaDualAtConjStablePlaceRhoId(isog,nu,m_b);
            assert alpha2 eq alpha and delta_inv2 eq delta_inv;
        end for;
        printf ".";
    end for;
    printf " all good!";
*/
