// Magma: load "verify_full_models.m";
// Independent verification of the five equations in Theorem 1.3.
// This checks the representatives, not the exhaustive count of isomorphism classes.
// Internally the equation is always w^2 + A*w + B = 0 (so B = -f in odd characteristic).

function PlaneReps(k)
    return [[k | 1,b,c] : b,c in k] cat
           [[k | 0,1,c] : c in k] cat [[k | 0,0,1]];
end function;

procedure CheckSmooth(A,B)
    k := BaseRing(Parent(A));
    C<u,v,w> := PolynomialRing(k,3);
    // The vertex [0:0:0:1] is not on the hypersurface. On each weight-one
    // chart smoothness over the algebraic closure is the unit-ideal test.
    for p in [[C | 1,u,v],[C | u,1,v],[C | u,v,1]] do
        g := w^2 + Evaluate(A,p)*w + Evaluate(B,p);
        I := ideal<C | [g] cat [Derivative(g,i) : i in [1..3]]>;
        assert (C!1) in I;
    end for;
end procedure;

function Fibre(a,b)
    return [Parent(a) | w : w in Parent(a) | w^2+a*w+b eq 0];
end function;

function PointKey(p,w)
    c := p[[i : i in [1..3] | p[i] ne 0][1]];
    return <p[1]/c,p[2]/c,p[3]/c,w/c^2>;
end function;

procedure VerifySurface(A,B,expectedBranch,label)
    CheckSmooth(A,B);
    k := BaseRing(Parent(A)); pts := PlaneReps(k);
    allX := {PointKey(p,w) : p in pts, w in k |
             w^2+Evaluate(A,p)*w+Evaluate(B,p) eq 0};
    branch := #[p : p in pts | #Fibre(Evaluate(A,p),Evaluate(B,p)) eq 1];
    assert branch eq expectedBranch;
    assert #allX eq (#k)^2+8*(#k)+1;
    covered := allX diff allX;
    nLifts := 0; nSplit := 0;
    C<s,t> := PolynomialRing(k,2);
    P1 := [[k | 1,c] : c in k] cat [[k | 0,1]];
    for line in pts do
        // Every rational target line occurs once, in dual coordinates.
        i := [j : j in [1..3] | line[j] ne 0][1];
        jh := [j : j in [1..3] | j ne i];
        U := [C | 0,0,0]; U[jh[1]] := s; U[jh[2]] := t;
        U[i] := -(line[jh[1]]*s+line[jh[2]]*t)/line[i];
        a := Evaluate(A,U); b := Evaluate(B,U);
        testPts := [[k | 1,0],[k | 0,1],[k | 1,1]];
        choices := [Fibre(Evaluate(a,p),Evaluate(b,p)) : p in testPts];
        lifts := 0;
        // A section is w=h(s,t) with h quadratic, determined by its values
        // at the three test points. Check the resulting polynomial identity.
        for h0 in choices[1] do
            for h2 in choices[2] do
                for h11 in choices[3] do
                    h := h0*s^2+(h11-h0-h2)*s*t+h2*t^2;
                    if h^2+a*h+b ne 0 then continue; end if;
                    lifts +:= 1;
                    for p in P1 do
                        Include(~covered,PointKey([Evaluate(g,p) : g in U],Evaluate(h,p)));
                    end for;
                end for;
            end for;
        end for;
        assert lifts in {0,2};
        if lifts eq 2 then nSplit +:= 1; end if;
        nLifts +:= lifts;
    end for;
    // Each graph is a rational curve of anticanonical degree one, hence a
    // (-1)-curve. The 56 distinct graphs account for all geometric lines.
    assert nSplit eq 28 and nLifts eq 56;
    assert covered eq allX;
    printf "%o: smooth; %o points; %o exceptional curves; all points covered; %o branch points.\n",
           label,#allX,nLifts,branch;
end procedure;

// Isomorphism over k=F16 for the pair whose smooth branch conics have 17 points.
// Matrices act on row coordinates. A smooth conic's nucleus must be preserved,
// so fixing the images of three conic points determines the entire projectivity.
function Nucleus(A)
    R := Parent(A); x:=R.1; y:=R.2; z:=R.3;
    return [MonomialCoefficient(A,m) : m in [y*z,x*z,x*y]];
end function;

function Frame(k,p1,p2,p3,p4)
    M := Matrix(k,[p1,p2,p3]);
    b := Vector(k,p4)*M^-1;
    assert &and[b[i] ne 0 : i in [1..3]];
    return DiagonalMatrix(k,Eltseq(b))*M;
end function;

function QuarticBits(g,mons,k0)
    return Vector(k0,&cat[Eltseq(MonomialCoefficient(g,m)) : m in mons]);
end function;

function IsoSmoothConics16(A,B,Ap,Bp)
    R:=Parent(A); k:=BaseRing(R); k0:=GF(2);
    x:=R.1; y:=R.2; z:=R.3;
    C1:=[p : p in PlaneReps(k) | Evaluate(A,p) eq 0];
    C2:=[p : p in PlaneReps(k) | Evaluate(Ap,p) eq 0];
    assert #k eq 16 and #C1 eq 17 and #C2 eq 17;
    S := Frame(k,C1[1],C1[2],C1[3],Nucleus(A))^-1;
    N := Nucleus(Ap);
    mons := [R | ];
    for i in [0..4] do
        for j in [0..4-i] do Append(~mons,x^i*y^j*z^(4-i-j)); end for;
    end for;
    qs := [x^2,x*y,x*z,y^2,y*z,z^2];
    // Since k is perfect, scale each projective matrix M so Ap(M)=A.
    // The remaining substitution is w'=w+Q, i.e. Bp(M)+B = Q^2+A*Q.
    rows := [QuarticBits((b*m)^2+A*(b*m),mons,k0)
             : b in [k.1^i : i in [0..3]], m in qs];
    V := RowSpace(Matrix(k0,[Eltseq(v) : v in rows]));
    coeff := MonomialCoefficient(A,x^2); assert coeff ne 0;
    for p1 in C2 do
      for p2 in C2 do
        if p1 eq p2 then continue; end if;
        for p3 in C2 do
            if p3 eq p1 or p3 eq p2 then continue; end if;
            M := S*Frame(k,p1,p2,p3,N);
            U := [&+[R.i*M[i,j] : i in [1..3]] : j in [1..3]];
            g := Evaluate(Ap,U); c := MonomialCoefficient(g,x^2)/coeff;
            assert c ne 0 and g eq c*A;
            // In F16, c^8 is the square root of c.
            U := [(c^8)^-1*v : v in U];
            if QuarticBits(Evaluate(Bp,U)+B,mons,k0) in V then return true; end if;
        end for;
      end for;
    end for;
    return false;
end function;

k0 := GF(2); P<t> := PolynomialRing(k0);
k<a> := ext<k0 | t^4+t+1>;
R<x,y,z> := PolynomialRing(k,3);
A1:=x^2+x*y+a^4*x*z+a^12*y^2+a^5*y*z+z^2;
B1:=a*x^3*y+a^5*x^2*y^2+a^13*x*y^3+a^6*x*y*z^2+a^6*y^3*z+a^11*y^2*z^2+a*y*z^3;
A2:=x^2+x*y+a^11*x*z+y^2+a^12*y*z+a^4*z^2;
B2:=a^2*x^3*y+a^10*x^2*y^2+a^2*x*y^3+x*y^2*z+x*y*z^2+a^6*y^3*z+a^2*y^2*z^2+a^5*y*z^3;
A3:=x^2+x*y+a^10*x*z+a^12*y^2+a^7*y*z+a^14*z^2;
B3:=a*x^3*y+a^5*x^2*y^2+a^13*x*y^3+a^8*x*y^2*z+a*x*y*z^2+a^11*y^3*z+a^14*y^2*z^2+a^9*y*z^3;
VerifySurface(A1,B1,17,"F16 X1");
VerifySurface(A2,B2,17,"F16 X2");
VerifySurface(A3,B3,1,"F16 X3");

// Explicit F16-isomorphism FROM the coefficient conjugate of X1 TO X2.
function Sigma(g)
    return &+[MonomialCoefficient(g,m)^2*m : m in Monomials(g)];
end function;
U := [a^3*x+a^4*y,z,a*x+a^5*y];
Q := a^2*x*y+a^13*x*z+a^5*y*z;
assert a^3*a^5-a*a^4 ne 0;
assert Evaluate(A2,U) eq Sigma(A1);
assert Q^2+Evaluate(A2,U)*Q+Evaluate(B2,U) eq Sigma(B1);
assert IsoSmoothConics16(Sigma(A1),Sigma(B1),A2,B2); // positive control
assert not IsoSmoothConics16(A1,B1,A2,B2);
print "F16: three distinct classes; Frobenius exchanges X1 and X2.";

k23:=GF(23); R23<X,Y,Z>:=PolynomialRing(k23,3);
F:=X^4+Y^4+Z^4;
G:=X^2*Y^2+X^2*Z^2+Y^2*Z^2;
VerifySurface(R23!0,-(F+6*G),24,"F23 X1");
VerifySurface(R23!0,-(F+4*G),0,"F23 X2");
print "F23: branch point counts distinguish the two classes.";
print "All model checks passed.";
