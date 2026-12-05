"""Retry point search on rank-one rows where ellrank found no witness."""
import argparse
from pathlib import Path
from common import rank_rows


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('paths',nargs='+')
    parser.add_argument('--effort',type=int,default=8)
    parser.add_argument('--min',type=int,default=-10**9)
    parser.add_argument('--max',type=int,default=10**9)
    args=parser.parse_args()
    print(Path(__file__).with_name('ranks.gp').read_text())
    print('setrand(43);')
    for d,(lo,hi,e,f,u,v,t) in sorted(rank_rows(args.paths).items()):
        if not (lo==hi==1 and not u and not v and args.min<=d<=args.max):
            continue
        print(f'''{{
          d={d}; k=16*d; E=ellinit([0,k]); F=ellinit([0,-27*k]);
          R=ellrank(E,{args.effort}); U=R[4];
          if(#U, V=apply(P->iso(k,P,1),U),
            S=ellrank(F,{args.effort}); V=S[4]; U=apply(P->iso(-27*k,P,3),V));
          if(#U,
            U=ellsaturation(E,U,4); V=ellsaturation(F,V,4);
            print(d,"\\t1\\t1\\t{e}\\t{f}\\t",U,"\\t",V,"\\t",elltors(E));
          );
        }}''')


if __name__ == '__main__':
    main()
