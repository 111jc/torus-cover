import Std

namespace TorusCover

/-- Total row distance; the theorems below require the two lengths to agree. -/
def cost (d : α → α → Nat) (x y : List α) : Nat := (List.zipWith d x y).sum

def InCode (C : α → Prop) (rows : List α) : Prop := ∀ c ∈ rows, C c

private theorem nearestRows (d : α → α → Nat) (C : α → Prop) (r : Nat)
    (near : ∀ x, ∃ c, C c ∧ d x c ≤ r) (x : List α) :
    ∃ z, z.length = x.length ∧ InCode C z ∧ cost d x z ≤ x.length * r := by
  induction x with
  | nil => exact ⟨[], rfl, by simp [InCode], by simp [cost]⟩
  | cons a x ih =>
    obtain ⟨b, hb, hdist⟩ := near a
    obtain ⟨z, hz, hc, hcost⟩ := ih
    refine ⟨b::z, by simp [hz], ?_, ?_⟩
    · intro w hw
      rcases List.mem_cons.mp hw with rfl | hw
      · exact hb
      · exact hc _ hw
    · simpa [cost, Nat.succ_mul, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]
        using Nat.add_le_add hdist hcost

private theorem privateRows (d : α → α → Nat) (C : α → Prop) (r : Nat)
    (probe : α → α)
    (gap : ∀ c, C c → ∀ b, C b → r ≤ d (probe c) b ∧ (d (probe c) b ≤ r → b = c))
    (z w : List α) (hz : InCode C z) (hw : InCode C w) (hl : w.length = z.length) :
    z.length*r ≤ cost d (z.map probe) w ∧
    (cost d (z.map probe) w ≤ z.length*r → w = z) := by
  induction z generalizing w with
  | nil =>
    cases w with
    | nil => simp [cost]
    | cons => simp at hl
  | cons a z ih =>
    cases w with
    | nil => simp at hl
    | cons b w =>
      obtain ⟨hb, hbeq⟩ := gap a (hz _ (by simp)) b (hw _ (by simp))
      obtain ⟨ht, hteq⟩ := ih w (fun c hc => hz c (.tail _ hc))
        (fun c hc => hw c (.tail _ hc)) (by simpa using hl)
      change (z.length+1)*r ≤ d (probe a) b + cost d (z.map probe) w ∧
        (d (probe a) b + cost d (z.map probe) w ≤ (z.length+1)*r → b::w=a::z)
      rw [Nat.add_mul, Nat.one_mul]
      exact ⟨by omega, fun h => by rw [hbeq (by omega), hteq (by omega)]⟩

/-- A private boundary point for each row converts covering into exact occurrence
of every ordered tuple of codewords, for every number of rows. -/
theorem private_product_iff (d : α → α → Nat) (C : α → Prop) (r m : Nat)
    (occurs : List α → Prop) (inside : ∀ z, occurs z → InCode C z)
    (near : ∀ x, ∃ c, C c ∧ d x c ≤ r) (probe : α → α)
    (gap : ∀ c, C c → ∀ b, C b → r ≤ d (probe c) b ∧ (d (probe c) b ≤ r → b = c)) :
    (∀ x : List α, x.length = m → ∃ w, occurs w ∧ w.length = m ∧ cost d x w ≤ m*r) ↔
    (∀ z : List α, z.length = m → InCode C z → occurs z) := by
  constructor
  · intro h z hl hc
    obtain ⟨w, hw, hlen, hdist⟩ := h (z.map probe) (by simpa using hl)
    have force := (privateRows d C r probe gap z w hc (inside w hw) (hlen.trans hl.symm)).2
    simpa [force (by simpa [hl] using hdist)] using hw
  · intro h x hx
    obtain ⟨w, hl, hc, hd⟩ := nearestRows d C r near x
    exact ⟨w, h w (hl.trans hx) hc, hl.trans hx, by simpa [hx] using hd⟩

end TorusCover
