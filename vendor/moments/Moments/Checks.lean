import Moments.Counting
namespace Moments

example (p : Data) : extract 3 p 1 1 = p 5 3 := by norm_num [extract, Square]
example (p : Data) : extract 3 p 1 2 = p 4 3 := by norm_num [extract, Square]
example (p : Data) : extract 3 p 2 1 = p 4 2 := by norm_num [extract, Square]
example (p : Data) : extract 3 p 3 3 = p 1 1 := by norm_num [extract, Square]
example (x : Data) (N : ℤ) : restore 3 N x 5 1 = N := by norm_num [restore, Triangle]
example (x : Data) (N : ℤ) : restore 3 N x 5 4 = 0 := by norm_num [restore, Triangle]
example (x : Data) : northwest x 2 = x 1 2 + x 2 1 := by
  have hi : Finset.Icc (1:ℤ) 2 = {1, 2} := by decide
  simp [northwest, hi]

#print axioms gtArrayEquiv
#print axioms count_eq
#print axioms natCard_eq
end Moments
