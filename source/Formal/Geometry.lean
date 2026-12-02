import Formal.Product

namespace TorusCover

def dist {n : Nat} (a b : BitVec n) : Nat :=
  (List.range n).countP (fun j => a.getLsbD j != b.getLsbD j)

/-- Bit zero is the leftmost displayed column. -/
def rowAt (rows : List (BitVec n)) (i : Nat) : BitVec n :=
  rows[i % rows.length]?.getD 0

def win (rows : List (BitVec n)) (i j : Nat) : BitVec n × BitVec n :=
  ((rowAt rows i).rotateRight j, (rowAt rows (i+1)).rotateRight j)

def Covers (rows : List (BitVec n)) (radius : Nat) : Prop :=
  ∀ a b : BitVec n, ∃ i < rows.length, ∃ j < n,
    dist a (win rows i j).1 + dist b (win rows i j).2 ≤ radius

/-- Establish the geometric meaning of a horizontal rotation. -/
theorem phase_bit (a : BitVec n) (j k : Nat) (hj : j < n) (hk : k < n) :
    (a.rotateRight j).getLsbD k = a.getLsbD ((j+k)%n) := by
  rw [BitVec.getLsbD_rotateRight, Nat.mod_eq_of_lt hj]
  by_cases h : k < n-j
  · simp [h, Nat.mod_eq_of_lt (show j+k<n by omega)]
  · have hn : n ≤ j+k := by omega
    have h2 : j+k-n < n := by omega
    simp [h, hk, Nat.mod_eq_sub_mod hn, Nat.mod_eq_of_lt h2,
      show k-(n-j) = j+k-n by omega]

/-- From a finite check on the integers 0 through 2^n-1 to all binary rows. -/
theorem allBits {n} (p : BitVec n → Bool)
    (h : (List.range (2^n)).all (fun k => p (BitVec.ofNat n k)) = true) :
    ∀ a : BitVec n, p a = true := by
  intro a
  simpa using List.all_eq_true.mp h a.toNat (List.mem_range.mpr a.isLt)

end TorusCover
