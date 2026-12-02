import Formal.Rectangle
import Formal.N5R1
import Formal.N5R2
import Formal.N6R1
import Formal.N6R2

namespace TorusCover

set_option maxRecDepth 65536
set_option maxHeartbeats 0

def farCheck (rows : List (BitVec n)) (r : Nat) (x y : BitVec n) : Bool :=
  (List.range rows.length).all (fun i => (List.range n).all (fun j =>
    decide (r ≤ dist x (win rows i j).1 + dist y (win rows i j).2)))

theorem far_sound {rows : List (BitVec n)} {r : Nat} {x y : BitVec n}
    (h : farCheck rows r x y = true) (hp : 0 < r) : ¬ Covers rows (r-1) := by
  intro near
  obtain ⟨i,hi,j,hj,hd⟩ := near x y
  have hrow := List.all_eq_true.mp h i (List.mem_range.mpr hi)
  have hdist := of_decide_eq_true (List.all_eq_true.mp hrow j (List.mem_range.mpr hj))
  omega

theorem exact_radii :
    (Covers rowsN5R1 1 ∧ ¬ Covers rowsN5R1 0) ∧
    (Covers rowsN5R2 2 ∧ ¬ Covers rowsN5R2 1) ∧
    (Covers rowsN6R1 1 ∧ ¬ Covers rowsN6R1 0) ∧
    (Covers rowsN6R2 2 ∧ ¬ Covers rowsN6R2 1) ∧
    (Covers rowsH 2 ∧ ¬ Covers rowsH 1) := by
  exact ⟨⟨coversN5R1,far_sound (r:=1) (x:=0) (y:=0) (by decide +kernel) (by decide)⟩,
         ⟨coversN5R2,far_sound (r:=2) (x:=0) (y:=0) (by decide +kernel) (by decide)⟩,
         ⟨coversN6R1,far_sound (r:=1) (x:=0) (y:=0) (by decide +kernel) (by decide)⟩,
         ⟨coversN6R2,far_sound (r:=2) (x:=0) (y:=7) (by decide +kernel) (by decide)⟩,
         ⟨coversH,far_sound (r:=2) (x:=1) (y:=1) (by decide +kernel) (by decide)⟩⟩

theorem exact_local_area :
    (∃ g, Periods g 40 7 ∧ LocalH g ∧ RectCovers g 40 7) ∧
    ∀ g h w, Periods g h w → LocalH g → RectCovers g h w →
      40 ≤ h ∧ 7 ∣ w ∧ 280 ≤ h*w :=
  ⟨⟨gridH,rectangle_sharp⟩,rectangle_lower⟩

end TorusCover

#print axioms TorusCover.private_product_iff
#print axioms TorusCover.exact_local_area
#print axioms TorusCover.exact_radii
#print axioms TorusCover.areaN5R1
#print axioms TorusCover.areaN5R2
#print axioms TorusCover.areaN6R1
#print axioms TorusCover.areaN6R2
