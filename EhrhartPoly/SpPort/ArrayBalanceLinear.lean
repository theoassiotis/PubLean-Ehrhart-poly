import EhrhartPoly.SpPort.RingArrayBalances

/-! # The integral linear maps underlying symplectic coordinate elimination -/

noncomputable section
namespace BaileyKeating
open Finset
variable (R : Type*) [CommRing R]

def arrayEntryLinear (r j : ℕ) : RingGrid R →ₗ[R] R where
  toFun x := x r j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def arrayRowLinear (t : ℕ) : RingGrid R →ₗ[R] R :=
  ∑ j ∈ range ((t+1)/2), arrayEntryLinear R (t-1) j

@[simp] theorem arrayRowLinear_apply (t : ℕ) (x : RingGrid R) :
    arrayRowLinear R t x = arrayRow x t := by
  simp only [arrayRowLinear, LinearMap.sum_apply, arrayEntryLinear, LinearMap.coe_mk,
    AddHom.coe_mk, arrayRow]

def arrayWeightLinear (j : ℕ) : RingGrid R →ₗ[R] R :=
  arrayRowLinear R (2*j)-2 • arrayRowLinear R (2*j-1)+arrayRowLinear R (2*j-2)

@[simp] theorem arrayWeightLinear_apply (j : ℕ) (x : RingGrid R) :
    arrayWeightLinear R j x = arrayWeight x j := by
  simp only [arrayWeightLinear, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, arrayRowLinear_apply, nsmul_eq_mul, Nat.cast_ofNat, arrayWeight]

def arrayBlockLinear (a β : ℕ) : RingGrid R →ₗ[R] R :=
  ∑ t ∈ range β, arrayWeightLinear R (a+t+1)

@[simp] theorem arrayBlockLinear_apply (a β : ℕ) (x : RingGrid R) :
    arrayBlockLinear R a β x = arrayBlock x a β := by
  simp only [arrayBlockLinear, LinearMap.sum_apply, arrayWeightLinear_apply, arrayBlock]

def arrayBalanceLinear (β i : ℕ) : RingGrid R →ₗ[R] R :=
  arrayBlockLinear R (2*i*β) β-arrayBlockLinear R ((2*i+1)*β) β

@[simp] theorem arrayBalanceLinear_apply (β i : ℕ) (x : RingGrid R) :
    arrayBalanceLinear R β i x = arrayBalance x β i := by
  simp only [arrayBalanceLinear, LinearMap.sub_apply, arrayBlockLinear_apply, arrayBalance]

def arrayHalfBalanceLinear (β i : ℕ) : RingGrid R →ₗ[R] R :=
  (∑ t ∈ range (β-1), arrayRowLinear R (2*(2*i*β+t+1))) -
  (∑ t ∈ range (β-1), arrayRowLinear R (2*((2*i+1)*β+t+1))) -
  (∑ t ∈ range β, arrayRowLinear R (2*(2*i*β+t+1)-1)) +
  (∑ t ∈ range β, arrayRowLinear R (2*((2*i+1)*β+t+1)-1))

@[simp] theorem arrayHalfBalanceLinear_apply (β i : ℕ) (x : RingGrid R) :
    arrayHalfBalanceLinear R β i x = arrayHalfBalance x β i := by
  simp only [arrayHalfBalanceLinear, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.sum_apply, arrayRowLinear_apply, arrayHalfBalance, arrayEven, arrayOdd]

def arrayTotalBalanceLinear (k β : ℕ) : RingGrid R →ₗ[R] R :=
  ∑ i ∈ range k, arrayHalfBalanceLinear R β i

@[simp] theorem arrayTotalBalanceLinear_apply (k β : ℕ) (x : RingGrid R) :
    arrayTotalBalanceLinear R k β x = arrayTotalBalance x k β := by
  simp only [arrayTotalBalanceLinear, LinearMap.sum_apply, arrayHalfBalanceLinear_apply, arrayTotalBalance]

end BaileyKeating
