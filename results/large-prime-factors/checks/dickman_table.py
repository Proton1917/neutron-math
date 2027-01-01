"""Generate candidate Dickman interpolation knots for GridDickmanTable.lean.

The two nonnegative values at each knot occupy 30 bits each. Lean checks
the endpoint conditions, the curvature bounds, and the slope inequalities.
"""
from pathlib import Path


def knots():
    h, unit, cap = 500, 10**9, 2000
    lo, hi = [unit] * (h + 1), [unit] * (h + 1)
    for i in range(h, 6 * h):
        left = (hi[i-h] + i - 1) // i
        right = (hi[i+1-h] + i) // (i+1)
        lower = (lo[i-h] - 3*cap) // i
        upper = (lo[i+1-h] - 3*cap) // (i+1)
        lo.append(lo[-1] - (left + right + 1) // 2)
        hi.append(hi[-1] - (lower + upper) // 2)
    return zip(lo, hi)


def main():
    packed = sum((a + (b << 30)) << (60*i) for i, (a, b) in enumerate(knots()))
    path = Path(__file__).resolve().parents[1] / "LargeFactors" / "GridDickmanTable.lean"
    path.write_text(f"""module

/-! Dickman 函数的分段二次界所用的节点。第 i 格的下、上端点值从第
60i 位起各占 30 位。生成程序见 checks/dickman_table.py。 -/

@[expose] public section
namespace LargeFactors.Projection.Numerical.Dickman

def knots : Nat := 0x{packed:x}

def lo (i : Nat) := (knots >>> (60*i)) % 1073741824
def hi (i : Nat) := (knots >>> (60*i+30)) % 1073741824

end LargeFactors.Projection.Numerical.Dickman
""", encoding="utf-8")


if __name__ == "__main__":
    main()
