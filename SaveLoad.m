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
// Copyright 2024, S. Marseglia
/////////////////////////////////////////////////////

// TODO FIXME add save-load delta


intrinsic SaveAbVarFqCommEndAlg(classes::SeqEnum[AbelianVarietyFq])->MonStgElt
{Given a sequence of abelian vareities belonging to an isogney class over Fq with commutative Fq-endomorphism algebra, returns a string containing all the info about the isomorphism classes of the varietis. This string can be loaded using LoadAbVarFqCommEndAlg defined below.}
    isog:=IsogenyClass(classes[1]);
    require forall{A:A in classes|IsogenyClass(A) eq isog} : "The abelian varieties need to belong to the same isogeny class.";
    require IsSquarefree(isog) : "The isogeny class needs to have squarefree Weil polynomial.";
    classes0:=[];
    for A in classes do
        tup:=A`IsomDataCommEndAlg;
        Append(~classes0,tup);
    end for;
    classes:=classes0;

    E:=Algebra(classes[1,1]);
    E:=[ Coefficients(DefiningPolynomial(F)) : F in Components(E) ];
    E:=Sprint(E);
    A:=Algebra(classes[1,2]);
    A:=[ Coefficients(DefiningPolynomial(F)) : F in Components(A) ];
    A:=Sprint(A);
    WR:=Order(classes[1,2]);
    _,WR:=PrintSeqAlgEtQElt(ZBasis(WR));
    ends:={@ iso[4] : iso in classes @};
    pics:=[* [ iso[3] : iso in classes | Order(iso[3]) eq S ] : S in ends *];
    Is:={@ iso[1] : iso in classes @};
    dms:={@ iso[2] : iso in classes @};
    slopes:={@ iso[5] : iso in classes @}; //either "(0,1)" or "all"
    assert #slopes eq 1;
    assert slopes[1] in {"(0,1)","all"};
    slopes:=slopes[1] eq "(0,1)" select "\"(0,1)\"" else "\"all\"";
    isom_classes_as_indices:=[];
    for iso in classes do
        I:=Index(Is,iso[1]);
        dm:=Index(dms,iso[2]);
        S:=Index(ends,iso[4]);
        L:=Index(pics[S],iso[3]);
        assert I ne 0 and dm ne 0 and S ne 0 and L ne 0;
        Append(~isom_classes_as_indices,[I,dm,L,S]);
    end for;
    isom_classes_as_indices:=Sprint(isom_classes_as_indices);

    ends_str:="[" cat Prune(&cat[ strS cat "," where _,strS:=PrintSeqAlgEtQElt(ZBasis(S)) : S in ends ]) cat "]";
    Is_str:="[" cat Prune(&cat[ strI cat "," where _,strI:=PrintSeqAlgEtQElt(ZBasis(I)) : I in Is ]) cat "]";
    dms_str:="[" cat Prune(&cat[ strdm cat "," where _,strdm:=PrintSeqAlgEtQElt(ZBasis(dm)): dm in dms ]) cat "]";
    pics_str:="[";
    for picS in pics do
        picS_str:="[";
        for L in picS do
            _,strL:=PrintSeqAlgEtQElt(ZBasis(L));
            picS_str cat:=strL cat ",";
        end for;
        Prune(~picS_str);
        picS_str cat:="]";
        pics_str cat:=picS_str cat ",";
    end for;
    Prune(~pics_str);
    pics_str cat:="]";

    R:=Order(classes[1,1]);
    assert assigned isog`SemilinearOperatorsWType;
    Qm0,qm0,FQm0,VQm0,den_idl,m0,J:=Explode(isog`SemilinearOperatorsWType);
    // F and V are saved by their values on a Z-basis zbJ of J, as elements of J, and not by their
    // values on the generators of Qm0. The generators of Qm0 depend on the Z-basis that J had when
    // Qm0 was created, and AlgEt can replace the Z-basis stored in J afterwards (see ReplaceZBasis
    // in AlgEt): so they cannot be recovered from the Z-basis of J printed here. The quotient map
    // qm0 does not change when the Z-basis of J is replaced, hence the values below are correct
    // for every Z-basis zbJ of J. See LoadAbVarFqCommEndAlg for how F and V are recovered.
    zbJ:=ZBasis(J);
    _,zbJ_str:=PrintSeqAlgEtQElt(zbJ);
    _,zbden_str:=PrintSeqAlgEtQElt(ZBasis(den_idl));
    _,imgsF_str:=PrintSeqAlgEtQElt([(FQm0(qm0(z)))@@qm0 : z in zbJ]); //in J
    _,imgsV_str:=PrintSeqAlgEtQElt([(VQm0(qm0(z)))@@qm0 : z in zbJ]); //in J
    slinop_str:=Sprintf("<%o,%o,%o,%o,%o>",m0,zbJ_str,zbden_str,imgsF_str,imgsV_str);

    output:="<" cat E cat "," cat A cat "," cat WR cat "," cat 
                ends_str cat "," cat 
                pics_str cat "," cat
                Is_str cat "," cat
                dms_str cat "," cat
                isom_classes_as_indices cat "," cat 
                slinop_str cat "," cat
                slopes cat ">"; 
    output:=StripWhiteSpace(output); // remove \n
    return output;
end intrinsic;

intrinsic LoadAbVarFqCommEndAlg(isog::IsogenyClassFq,input::MonStgElt)->SeqEnum[AbelianVarietyFq]
{Given an isogeny class of abelian varieties over Fq with commutative Fq-endomorphism algebra and the string produced by SaveAbVarFqCommEndAlg, returns the sequence of abelian varieties which is stored in the string. The SemilinearOperator attribute of isog is populated (see SemilinearOperators for details).}
    input:=eval(input);
    PP<x>:=PolynomialRing(Integers());
    R:=ZFVOrder(isog);
    E:=Algebra(R);
    _,_,_,_,A,_,_,_,WR0:=DieudonneAlgebraCommEndAlg(isog);
    A_test:=EtaleAlgebra([NumberField(PP!f) : f in input[2]]);
    WR:=Order([A!z : z in input[3]]);
    assert WR0 eq WR;
    assert input[2] eq [Coefficients(DefiningPolynomial(K)):K in Components(A_test)];
    ends:=[Order([E!z : z in S]) : S in input[4]];
    pics:=[* [ Ideal(ends[i_picS],[E!z : z in L]) : L in input[5,i_picS] ] : i_picS in [1..#input[5]] *];
    Is:=[ Ideal(R,[E!z:z in I]) : I in input[6] ];
    dms:=[ Ideal(WR,[A!z:z in dm]) : dm in input[7] ];
    output:=[];
    slopes:=input[10];
    for iso in input[8] do
        AV:=AbelianVarietyCommEndAlg(isog,<Is[iso[1]],dms[iso[2]],pics[iso[4],iso[3]],ends[iso[4]],slopes>);
        AV`EndomorphismRing:=ends[iso[4]];
        Append(~output,AV);
    end for;

    slinop:=input[9];
    m0:=slinop[1];
    zbJ:=[A!z:z in slinop[2]]; // the Z-basis of J on which F and V are saved
    J:=Ideal(WR,zbJ);
    den_idl:=Ideal(WR,[A!z:z in slinop[3]]);
    p:=CharacteristicFiniteField(isog);
    assert p^m0*J subset den_idl;
    // The generators of Qm0 depend on the Z-basis stored in J, which need not be zbJ.
    Qm0,qm0:=Quotient(J,den_idl);
    assert Index(J,den_idl) eq #Qm0;
    imgsF:=[A!z:z in slinop[4]]; // imgsF[j] in J represents F(zbJ[j]) modulo den_idl
    imgsV:=[A!z:z in slinop[5]]; // imgsV[j] in J represents V(zbJ[j]) modulo den_idl
    // Strings produced by earlier versions of SaveAbVarFqCommEndAlg contain the values of F and V
    // on the generators of Qm0, which are usually fewer than the elements of zbJ.
    require #imgsF eq #zbJ and #imgsV eq #zbJ : "The input string must be produced by the current version of SaveAbVarFqCommEndAlg.";
    assert forall{z:z in imgsF|z in J};
    assert forall{z:z in imgsV|z in J};
    imgsF:=[qm0(z):z in imgsF];
    imgsV:=[qm0(z):z in imgsV];
    // The images of the generators of Qm0: if x in J is a preimage of Qm0.i, then
    // x = sum_j c_j*zbJ[j] with c_j integers, since zbJ is a Z-basis of J, and hence
    // F(Qm0.i) = sum_j c_j*F(qm0(zbJ[j])), and similarly for V.
    coords:=AbsoluteCoordinates([ Qm0.i@@qm0 : i in [1..Ngens(Qm0)] ],zbJ);
    coords:=[ ChangeUniverse(c,Integers()) : c in coords ]; // fails if a coordinate is not an integer
    FQm0:=hom<Qm0->Qm0 | [ &+[ c[j]*imgsF[j] : j in [1..#zbJ] ] : c in coords ]>;
    VQm0:=hom<Qm0->Qm0 | [ &+[ c[j]*imgsV[j] : j in [1..#zbJ] ] : c in coords ]>;
    assert forall{i:i in [1..Ngens(Qm0)] | FQm0(VQm0(Qm0.i)) eq p*Qm0.i};
    assert forall{i:i in [1..Ngens(Qm0)] | VQm0(FQm0(Qm0.i)) eq p*Qm0.i};
    if GetAssertions() ge 2 then
        // the loaded Dieudonne modules are contained in J and their images in Qm0 are F,V-stable
        for dm in dms do
            assert2 dm subset J;
            dmQ:=sub<Qm0 | [ qm0(z) : z in ZBasis(dm) ]>;
            assert2 sub<Qm0 | [ Qm0 | FQm0(g) : g in Generators(dmQ) ] cat [ Qm0 | VQm0(g) : g in Generators(dmQ) ]> subset dmQ;
        end for;
    end if;
    isog`SemilinearOperatorsWType:=<Qm0,qm0,FQm0,VQm0,den_idl,m0,J,slopes>; // as in SemilinearOperatorsWType
    return output;
end intrinsic;

/*
    
    // The following code recomputes the isomorphism classes for the examples in the paper, 
    // produces the string to save them, and test that loading is successful.

    SetDebugOnError(true);
    SetAssertions(2);

    AttachSpec("depends.spec");
    AttachSpec("spec");

    fld:="~/IsomClAbVarFqCommEndAlg/examples/";
    PP<x>:=PolynomialRing(Integers());
    check:=Split(Pipe("ls " cat fld,"r"));
    inputs:=[
    <(x^2-2*x+4)*(x^2+2*x+4),"2.4.a_e">,
    <x^6 + 11*x^5 + 60*x^4 + 208*x^3 + 480*x^2 + 704*x + 512,"3.8.l_ci_ia">,
    <x^8+x^7+x^6+4*x^5-4*x^4+16*x^3+16*x^2+64*x + 256,"4.4.b_b_e_ae">,
    <x^8 - 6*x^7 + 18*x^6 - 36*x^5 + 68*x^4 - 144*x^3 + 288*x^2 - 384*x + 256,"4.4.ag_s_abk_cq">,
    <x^6 - x^5 - 3*x^4 + 45*x^3 - 27*x^2 - 81*x + 729,"3.9.ab_ad_bt">
    ];

    for method in ["(0,1)","all"], input in inputs do
        h,file:=Explode(input);
        printf "%o : ",file;
        assert IsSquarefree(h);
        isog:=IsogenyClass(h);

        // saving data
        t0:=Cputime();
        iso:=IsomorphismClassesCommEndAlg(isog:slopesDieudonneModules:=method);
        t1:=Cputime(t0);
        tot:=#iso;
        printf "computed %o isomorphism classes with method %o in %o seconds; saving...",tot,method,t1;
        str:=SaveAbVarFqCommEndAlg(iso);
        printf "loading...";
        delete isog;
        delete iso;
        isog:=IsogenyClass(h);
        assert tot eq #LoadAbVarFqCommEndAlg(isog,str); 
        printf "done\n";
    end for;

*/

/* TESTS

    printf "### Testing SaveAbVarFqCommEndAlg and LoadAbVarFqCommEndAlg:";
    //AttachSpec("depends.spec"); AttachSpec("spec");
    SetAssertions(2);
    PP<x>:=PolynomialRing(Integers());
    // As in tests/TEST.m: the isomorphism classes are saved, loaded in a new isogeny class, and compared. The
    // loaded Dieudonne modules must be stable under the loaded semilinear operators.
    for h in [ x^2+9, x^4+2*x^3+8*x^2+8*x+16, x^6-3*x^4+2*x^3-12*x^2+64 ] do
        for slopes in ["(0,1)","all"] do
            isog:=IsogenyClass(h);
            iso:=IsomorphismClassesCommEndAlg(isog : slopesDieudonneModules:=slopes);
            str:=SaveAbVarFqCommEndAlg(iso);
            isog_test:=IsogenyClass(h);
            iso_test:=LoadAbVarFqCommEndAlg(isog_test,str);
            assert #iso eq #iso_test;
            Q,qm,F,V,dJ,_,J:=SemilinearOperators(isog_test); // of the loaded isogeny class
            assert #Q eq #Quotient(J,dJ);
            for i in [1..#iso] do
                I,M,L,S:=IsomDataCommEndAlg(iso[i]);
                II,MM,LL,SS:=IsomDataCommEndAlg(iso_test[i]);
                // myHash depends only on the lattice: it can be compared across the two isogeny classes
                assert myHash(II) eq myHash(I) and myHash(MM) eq myHash(M);
                assert myHash(LL) eq myHash(L) and myHash(SS) eq myHash(S);
                assert MM subset J;
                MQ:=sub< Q | [ qm(z) : z in ZBasis(MM) ] >;
                assert sub< Q | [ F(MQ.j) : j in [1..Ngens(MQ)] ] > subset MQ;
                assert sub< Q | [ V(MQ.j) : j in [1..Ngens(MQ)] ] > subset MQ;
            end for;
            printf ".";
        end for;
    end for;
    SetAssertions(1);
    printf " all good!";
*/
