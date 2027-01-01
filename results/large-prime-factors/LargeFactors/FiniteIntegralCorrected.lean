module

public import LargeFactors.GridMean
public import LargeFactors.NumericalProbability

/-! 二阶矩的整数卷积。每个系数使用 96 位，乘积的指定系数记录
有序标记对的全部贡献。 -/

@[expose] public section
namespace LargeFactors.Projection.Numerical.Corrected

def radix : ℕ := 79228162514264337593543950336

def pack (f : ℕ → ℕ) (n : ℕ) : ℕ → ℕ → ℕ
  | 0, j => if j < n then f j else 0
  | d+1, j => if j < n then pack f n d j +
      (pack f n d (j+2^d) <<< (96*2^d)) else 0

def digit (v i : ℕ) := (v >>> (96*i)) % radix

def d (i : ℕ) := i-1110

def low (i j : ℕ) := Beta.lo j + 2000*(i-j-2001)
def high (i j : ℕ) := Beta.hi j + 2000*(i-j-1999)

def moment0 (i : ℕ) (positive : Bool) :=
  if positive then rhoLo i (d i) else rhoHi (i+1) (i-1109)

def firstTerm (i j : ℕ) := low i j * rhoLo (i+1-j) (d i)

def moment1 (i : ℕ) := total (firstTerm i) 11 (d i)

def diagonal (i j : ℕ) := high i j ^ 2 * (j+1)

def rhoCoeff (i k : ℕ) :=
  if k ≤ d i + 4 then 1000000001 else rhoHi (k-3) (d i+1)

def moment2 (i : ℕ) :=
  let t := pack (rhoCoeff i) (i+3) 12 0
  let h := pack (high i) (d i+1) 11 0
  let p := pack (diagonal i) (d i+1) 11 0
  digit (h*h*t) (i+1) + digit (p*t) (i+2)

def wl (i : ℕ) : ℤ :=
  -46763488797-200000*(↑(i-1999:ℕ):ℤ)^2+400000*(2499-i:ℤ)*↑(i-2000:ℕ)

def wh (i : ℕ) : ℤ :=
  -46736092484-200000*(↑(i-2000:ℕ):ℤ)^2+400000*(2500-i:ℤ)*↑(i-1999:ℕ)

def poly (w v : ℤ) :=
  -76580*10^24-1311745*10^12*w-41335266*w*w+153159*10^12*v+2171916*v*w

def constant (i : ℕ) := corners poly (wl i) (wh i) (uLo i) (uHi i)
def linear (i : ℕ) := -1311745*10^12-2*41335266*wh i+2171916*uLo i

def preValue (i : ℕ) : ℤ := constant i * ↑(moment0 i (decide (0 ≤ constant i))) +
  linear i * ↑(moment1 i) * 200 - 41335266 * (↑(moment2 i):ℤ) * 40000

def value (i : ℕ) := weighted (1360+i) (preValue (1360+i))

end LargeFactors.Projection.Numerical.Corrected
