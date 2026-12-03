"""Generate exact membership certificates for five ordinary-strip patterns.

Run on the shared CAS/Lean host with its existing slot. The CAS output is
certificate data and must be checked before being used as a proof.
"""

import argparse
import itertools
from pathlib import Path
import subprocess

import sympy as sp

PATS = ("100", "103", "123", "133", "300")
x1, x2, x3, y1, y2, y3 = sp.symbols("x1 x2 x3 y1 y2 y3", real=True)
X = (0, x1, x2, x3)
Y = (1, y1, y2, y3)
W = [x + sp.I*y for x, y in zip(X, Y)]
TARGETS = {
    "100": ["1"],
    "103": ["x3^2+3*y3^2-2*y3+3"],
    "123": ["y2+1"],
    "133": ["1"],
    "300": ["3*y3^2+4*y3-3"],
}


def singular(poly):
    return str(sp.expand(poly)).replace("**", "^")


def equations(pat):
    out = []
    for m, target in enumerate(map(int, pat)):
        a, b = [j for j in range(4) if j not in (m, target)]
        z = W[m]
        row = sp.expand((z-W[a])*(z-W[b])*(z-sp.conjugate(W[target]))
                        -(z-sp.conjugate(W[a]))*(z-sp.conjugate(W[b]))*(z-W[target]))
        out.extend((singular(sp.re(row)/(2*Y[m])), singular(-sp.im(row)/2)))
    return out


def driver(pat, output, timeout):
    clauses = [f"poly f={target}; scan(f,{i}); kill f;"
               for i, target in enumerate(TARGETS[pat])]
    fac = [y1, y2, y3]
    fac.extend((X[i]-X[j])**2+(Y[i]-Y[j])**2 for i, j in itertools.combinations(range(4), 2))
    loc = (output / pat).resolve()
    inp = """
ring r=0,(x1,x2,x3,y1,y2,y3),dp;
option(redSB);
ideal F={} ;
ideal S=std(F);
ideal H={};
size(S);
string outfile="{}";
proc scan(poly f, int target)
{{
 int e; int k; int i; int j;
 intvec keep;
 poly rem; poly tmp;
 for(e=1;e<=4;e++)
 {{
   rem=reduce(f^e,S);
   for(k=0;k<=5;k++)
   {{
     if(rem==0)
     {{
       print("FOUND "+string(target)+" "+string(e)+" "+string(k));
       for(i=1;i<=size(H);i++) {{ keep[i]=1; }}
       for(j=1;j<=size(H);j++)
       {{
         tmp=reduce(f^e,S);
         for(i=1;i<=size(H);i++)
         {{
           if(i!=j && keep[i]) {{ tmp=reduce(tmp*H[i]^k,S); }}
         }}
         if(tmp==0) {{ keep[j]=0; }}
       }}
       print("START LIFT "+string(keep));
       poly g=f^e;
       for(i=1;i<=size(H);i++) {{ if(keep[i]) {{ g=g*H[i]^k; }} }}
       matrix M=lift(F,ideal(g));
       matrix V[1][6]=F[1],F[2],F[3],F[4],F[5],F[6];
       matrix check=V*M;
       if(check[1,1]!=g) {{ ERROR("bad lift"); }}
       for(i=1;i<=6;i++) {{ write(outfile,string(M[i,1])); }}
       write(outfile,"TARGET "+string(target)+" "+string(e)+" "+string(k));
       write(outfile,"FACTORS "+string(keep));
       print("DONE");
       return();
     }}
     for(i=1;i<=size(H);i++) {{ rem=reduce(rem*H[i],S); }}
   }}
 }}
 print("NO SMALL POWER "+string(target));
}}
{}
exit;
""".format(",".join(equations(pat)), ",".join(map(singular, fac)), loc, "\n".join(clauses))
    (output / f"{pat}.sing").write_text(inp)
    with (output / f"{pat}.log").open("w") as log:
        proc = subprocess.run(["Singular", "-q", str(output / f"{pat}.sing")], text=True,
                              stdout=log, stderr=subprocess.STDOUT, timeout=timeout)
    print(f"{pat}: Singular exit {proc.returncode}", flush=True)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("out", type=Path)
    parser.add_argument("patterns", choices=PATS, nargs="+")
    parser.add_argument("--timeout", type=int, default=30)
    args = parser.parse_args()
    args.out.mkdir(exist_ok=True, parents=True)
    for pattern in args.patterns:
        try:
            driver(pattern, args.out, args.timeout)
        except subprocess.TimeoutExpired:
            print(f"{pattern}: timeout", flush=True)


if __name__ == "__main__":
    main()
