"""Run both independent checks and validate every rational value in main.tex."""
import runpy
from fractions import Fraction as F
from pathlib import Path
from check import coefficients

HERE = Path(__file__).resolve().parent


def main():
    for name in ("check.py", "audit.py"):
        runpy.run_path(str(HERE / name), run_name="__main__")

    cases = {
        3: ([0, F(-1,3), -1, -2], [1,F(-1,27),1,-3]),
        4: ([0,F(-1,4),F(-1,2),-1,-3], [1,F(-9,256),F(7,16),-3,217]),
        5: ([0,F(-1,6),F(-1,3),F(-1,2),-2,-3],
            [1,F(-35,1944),F(64,243),F(-5,8),173,-1040]),
    }
    for k,(xs,expected) in cases.items():
        p = coefficients(k)
        ys = [sum(c * F(x)**d for d,c in enumerate(p)) for x in xs]
        assert ys == expected, (k,ys)
        assert all(a>b for a,b in zip(xs,xs[1:]))
        assert len(xs) == k+1 and p[-1] > 0
        assert all((-1)**i*y>0 for i,y in enumerate(ys))
        print(f"Manuscript rational evaluations k={k}: PASS")
    print("All computational checks passed. This is not a Lean proof.")


if __name__ == "__main__":
    main()
