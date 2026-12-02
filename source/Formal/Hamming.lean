import Formal.Geometry

namespace TorusCover

set_option maxHeartbeats 0
set_option maxRecDepth 65536

abbrev Word := BitVec 7

/-- Polynomial multiples of 1+X+X^3 of degree less than 7, low bit first. -/
def H : List Word := [0,11,22,29,39,44,49,58,69,78,83,88,98,105,116,127]
def probe (a : Word) := a ^^^ 1

theorem nearest (x : Word) : ∃ c ∈ H, dist x c ≤ 1 := by
  have h : (List.range (2^7)).all (fun k =>
      H.any (fun c => decide (dist (BitVec.ofNat 7 k) c ≤ 1))) = true := by decide +kernel
  obtain ⟨c,hc,hd⟩ := List.any_eq_true.mp
    (allBits (fun t => H.any (fun c => decide (dist t c ≤ 1))) h x)
  exact ⟨c,hc,of_decide_eq_true hd⟩

theorem boundary (c : Word) (hc : c ∈ H) (b : Word) (hb : b ∈ H) :
    1 ≤ dist (probe c) b ∧ (dist (probe c) b ≤ 1 → b = c) := by
  have h : H.all (fun c => H.all (fun b =>
    decide (1 ≤ dist (probe c) b ∧ (dist (probe c) b ≤ 1 → b = c)))) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h c hc) b hb)

theorem closedRot (c : Word) (hc : c ∈ H) (j : Nat) (hj : j < 7) : c.rotateRight j ∈ H := by
  have h : H.all (fun c => (List.range 7).all (fun j => decide (c.rotateRight j ∈ H))) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h c hc) j (List.mem_range.mpr hj))

def rowKey (a b : Word) (j : Nat) := (a.rotateRight j).toNat*128+(b.rotateRight j).toNat
def key (a b : Word) := ((List.range 7).map (rowKey a b)).foldl min 16384
def keys := (H.flatMap (fun a => H.map (key a))).eraseDups

theorem keyStats : keys.Nodup ∧ keys.length = 40 := by decide +kernel

theorem keyShift (a b : Word) (ha : a ∈ H) (hb : b ∈ H) (j : Nat) (hj : j < 7) :
    key (a.rotateRight j) (b.rotateRight j) = key a b := by
  have h : H.all (fun a => H.all (fun b => (List.range 7).all (fun j =>
    decide (key (a.rotateRight j) (b.rotateRight j) = key a b)))) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp
    (List.all_eq_true.mp (List.all_eq_true.mp h a ha) b hb) j (List.mem_range.mpr hj))

theorem keySource {k : Nat} (hk : k ∈ keys) : ∃ a ∈ H, ∃ b ∈ H, key a b = k := by
  have h : keys.all (fun t => decide (t ∈ H.flatMap (fun a => H.map (key a)))) = true := by
    decide +kernel
  have : k ∈ H.flatMap (fun a => H.map (key a)) := of_decide_eq_true (List.all_eq_true.mp h k hk)
  obtain ⟨a,ha,hb⟩ := List.mem_flatMap.mp this
  obtain ⟨b,hb,he⟩ := List.mem_map.mp hb
  exact ⟨a,ha,b,hb,he⟩

/-- Counting distinct requirements against a list of slots with repeats allowed. -/
theorem slots {xs ys : List Nat} (nd : xs.Nodup) (sub : ∀ x ∈ xs, x ∈ ys) :
    xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨hnot, hnd⟩ := List.nodup_cons.mp nd
    have ha := sub a (by simp)
    have h := ih (ys := ys.erase a) hnd (by
      intro b hb
      have hne : b ≠ a := by intro he; subst b; exact hnot hb
      exact (List.mem_erase_of_ne hne).mpr (sub b (.tail _ hb)))
    have hpos : 0 < ys.length := List.length_pos_of_mem ha
    rw [List.length_erase_of_mem ha] at h
    simp only [List.length_cons]; omega

def hits (rows : List Word) (a b : Word) : Bool :=
  (List.range rows.length).any (fun i => (List.range 7).any (fun j => win rows i j == (a,b)))

theorem hits_spec {rows : List Word} {a b : Word} :
    hits rows a b = true ↔ ∃ i < rows.length, ∃ j < 7, win rows i j = (a,b) := by
  simp [hits, List.any_eq_true]

def rowsH : List Word := [0,127,127,29,127,11,127,0,29,116,39,88,39,22,83,58,29,69,49,11,
  83,39,44,58,88,44,105,58,58,44,69,22,78,69,78,0,11,22,22,0]

theorem productHits : ∀ a ∈ H, ∀ b ∈ H, hits rowsH a b = true := by
  have h : H.all (fun a => H.all (hits rowsH a)) = true := by decide +kernel
  exact fun a ha b hb => List.all_eq_true.mp (List.all_eq_true.mp h a ha) b hb

theorem coversH : Covers rowsH 2 := by
  intro x y
  obtain ⟨a,ha,hd⟩ := nearest x
  obtain ⟨b,hb,he⟩ := nearest y
  obtain ⟨i,hi,j,hj,hw⟩ := hits_spec.mp (productHits a ha b hb)
  refine ⟨i,hi,j,hj,?_⟩
  rw [hw]; exact Nat.add_le_add hd he

theorem rowAt_mem (rows : List (BitVec n)) (h : 0 < rows.length) (i : Nat) :
    rowAt rows i ∈ rows := by
  have hi := Nat.mod_lt i h
  simp [rowAt, List.getElem?_eq_getElem hi]

theorem forcePair {x y a b : Word} (hx : x ∈ H) (hy : y ∈ H) (ha : a ∈ H) (hb : b ∈ H)
    (hd : dist (probe x) a + dist (probe y) b ≤ 2) : a = x ∧ b = y := by
  obtain ⟨h₁,h₂⟩ := boundary x hx a ha
  obtain ⟨h₃,h₄⟩ := boundary y hy b hb
  exact ⟨h₂ (by omega),h₄ (by omega)⟩

theorem height_bound (rows : List Word) (hc : ∀ a ∈ rows, a ∈ H) (hv : Covers rows 2) :
    40 ≤ rows.length := by
  obtain ⟨i,hi,_⟩ := hv 0 0
  have hpos : 0 < rows.length := by omega
  let bands := (List.range rows.length).map (fun i => key (rowAt rows i) (rowAt rows (i+1)))
  have sub : ∀ k ∈ keys, k ∈ bands := by
    intro k hk
    obtain ⟨a,ha,b,hb,he⟩ := keySource hk
    obtain ⟨i,hi,j,hj,hd⟩ := hv (probe a) (probe b)
    have h₁ := hc _ (rowAt_mem rows hpos i)
    have h₂ := hc _ (rowAt_mem rows hpos (i+1))
    obtain ⟨hx,hy⟩ := forcePair ha hb (closedRot _ h₁ j hj) (closedRot _ h₂ j hj) hd
    apply List.mem_map.mpr
    refine ⟨i,List.mem_range.mpr hi,?_⟩
    rw [← keyShift _ _ h₁ h₂ j hj, hx, hy, he]
  have h := slots keyStats.1 sub
  simpa [bands, keyStats.2] using h

theorem sharpH : (rowsH.length = 40 ∧ (∀ a ∈ rowsH, a ∈ H) ∧ Covers rowsH 2) ∧
    (∀ rows : List Word, (∀ a ∈ rows, a ∈ H) → Covers rows 2 → 40 ≤ rows.length) := by
  have h : rowsH.all (fun a => decide (a ∈ H)) = true := by decide
  exact ⟨⟨rfl,fun a ha => of_decide_eq_true (List.all_eq_true.mp h a ha), coversH⟩, height_bound⟩

end TorusCover
