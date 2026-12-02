import Formal.Hamming

namespace TorusCover

set_option maxHeartbeats 0
set_option maxRecDepth 65536

abbrev Grid := Nat → Nat → Bool

def read7 (g : Grid) (i j : Nat) : Word :=
  BitVec.ofBoolListLE [g i j, g i (j+1), g i (j+2), g i (j+3),
    g i (j+4), g i (j+5), g i (j+6)]

theorem read_bit (g : Grid) (i j k : Nat) (hk : k < 7) :
    (read7 g i j).getLsbD k = g i (j+k) := by
  unfold read7
  rw [BitVec.getLsb_ofBoolListLE]
  rcases (show k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 by omega) with
    rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

def LocalH (g : Grid) := ∀ i j, read7 g i j ∈ H
def RectCovers (g : Grid) (h w : Nat) :=
  ∀ x y : Word, ∃ i < h, ∃ j < w, dist x (read7 g i j) + dist y (read7 g (i+1) j) ≤ 2
def Periods (g : Grid) (h w : Nat) :=
  (∀ i j, g (i+h) j = g i j) ∧ (∀ i j, g i (j+w) = g i j)

def overlap (a b : Word) : Bool :=
  (List.range 6).all (fun k => b.getLsbD k == a.getLsbD (k+1))

private theorem legalStep {a b : Word} (ha : a ∈ H) (hb : b ∈ H) (ho : overlap a b = true) :
    b = a.rotateRight 1 := by
  have h : H.all (fun a => H.all (fun b => decide (overlap a b = true → b = a.rotateRight 1)))
      = true := by decide +kernel
  exact (of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h a ha) b hb)) ho

private theorem advance (a : Word) (ha : a ∈ H) (j : Nat) (hj : j < 7) :
    (a.rotateRight j).rotateRight 1 = a.rotateRight ((j+1)%7) := by
  have h : H.all (fun a => (List.range 7).all (fun j =>
    decide ((a.rotateRight j).rotateRight 1 = a.rotateRight ((j+1)%7)))) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h a ha) j (List.mem_range.mpr hj))

theorem locked (g : Grid) (loc : LocalH g) (i j t : Nat) :
    read7 g i (j+t) = (read7 g i j).rotateRight (t%7) := by
  induction t with
  | zero =>
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    rw [phase_bit _ _ _ (by decide) hk]
    simp [Nat.mod_eq_of_lt hk]
  | succ t ih =>
    have step : overlap (read7 g i (j+t)) (read7 g i (j+(t+1))) = true := by
      apply List.all_eq_true.mpr
      intro k hk
      have hk' := List.mem_range.mp hk
      rw [beq_iff_eq, read_bit _ _ _ _ (by omega), read_bit _ _ _ _ (by omega)]
      congr 1
      omega
    rw [legalStep (loc _ _) (loc _ _) step, ih, advance _ (loc _ _) _ (by omega)]
    congr 1
    omega

private theorem read_period (g : Grid) (w : Nat) (hp : ∀ i j, g i (j+w)=g i j) (i j : Nat) :
    read7 g i (j+w) = read7 g i j := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  rw [read_bit _ _ _ _ hk, read_bit _ _ _ _ hk, show j+w+k=j+k+w by omega, hp]

/-- Rectangular periods can be arbitrary. The local seven-column constraint and
the covering property force a multiple of seven columns and at least 40 rows. -/
theorem rectangle_lower (g : Grid) (h w : Nat) (p : Periods g h w)
    (loc : LocalH g) (cover : RectCovers g h w) : 40 ≤ h ∧ 7 ∣ w ∧ 280 ≤ h*w := by
  have occurrence : ∀ a ∈ H, ∀ b ∈ H, ∃ i < h, ∃ j < w,
      read7 g i j = a ∧ read7 g (i+1) j = b := by
    intro a ha b hb
    obtain ⟨i,hi,j,hj,hd⟩ := cover (probe a) (probe b)
    exact ⟨i,hi,j,hj,forcePair ha hb (loc _ _) (loc _ _) hd⟩
  let bands := (List.range h).map (fun i => key (read7 g i 0) (read7 g (i+1) 0))
  have sub : ∀ k ∈ keys, k ∈ bands := by
    intro k hk
    obtain ⟨a,ha,b,hb,he⟩ := keySource hk
    obtain ⟨i,hi,j,_,hx,hy⟩ := occurrence a ha b hb
    have h₁ := locked g loc i 0 j
    have h₂ := locked g loc (i+1) 0 j
    simp only [Nat.zero_add] at h₁ h₂
    apply List.mem_map.mpr
    exact ⟨i,List.mem_range.mpr hi,by
      rw [← keyShift _ _ (loc i 0) (loc (i+1) 0) (j%7) (by omega), ← h₁, ← h₂, hx, hy, he]⟩
  have hh : 40 ≤ h := by simpa [bands,keyStats.2] using slots keyStats.1 sub
  obtain ⟨i,_,j,hj,hx,_⟩ := occurrence 11 (by decide) 0 (by decide)
  have hs := locked g loc i j w
  rw [read_period g w p.2, hx] at hs
  have h0 : w%7=0 := by
    rcases (show w%7=0 ∨ w%7=1 ∨ w%7=2 ∨ w%7=3 ∨ w%7=4 ∨ w%7=5 ∨ w%7=6 by omega) with
      ht|ht|ht|ht|ht|ht|ht
    · exact ht
    all_goals rw [ht] at hs; contradiction
  exact ⟨hh, Nat.dvd_of_mod_eq_zero h0, Nat.mul_le_mul hh (show 7 ≤ w by omega)⟩

def gridH (i j : Nat) : Bool := (rowAt rowsH i).getLsbD (j%7)

private theorem grid_read (i j : Nat) : read7 gridH i j = (rowAt rowsH i).rotateRight (j%7) := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  rw [read_bit _ _ _ _ hk, phase_bit _ _ _ (by omega) hk]
  unfold gridH
  congr 1
  omega

theorem rectangle_sharp : Periods gridH 40 7 ∧ LocalH gridH ∧ RectCovers gridH 40 7 := by
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · intro i j
    simp [gridH,rowAt,show rowsH.length=40 by rfl]
  · intro i j
    simp [gridH]
  · intro i j
    rw [grid_read]
    exact closedRot _ (sharpH.1.2.1 _ (rowAt_mem rowsH (by decide) i)) _ (by omega)
  · intro x y
    obtain ⟨i,hi,j,hj,hd⟩ := coversH x y
    refine ⟨i,hi,j,hj,?_⟩
    simpa only [grid_read, Nat.mod_eq_of_lt hj, win] using hd

end TorusCover
