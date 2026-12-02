import Formal.Geometry

namespace TorusCover

/-- At each pair of target rows the packed table names a cell. The validator
checks its coordinates and recomputes both distances from the actual torus. -/
def goodCell (rows : List (BitVec n)) (r bits : Nat) (table : Array Nat)
    (a b : BitVec n) : Bool :=
  let packed := table[a.toNat]?.getD 0
  let p := (packed >>> (b.toNat * bits)) % (2^bits)
  let i := p / n
  let j := p % n
  let w := win rows i j
  decide (i < rows.length ∧ j < n ∧ dist a w.1 + dist b w.2 ≤ r)

def checkAt (rows : List (BitVec n)) (r bits : Nat) (table : Array Nat)
    (a : BitVec n) : Bool :=
  (List.range (2^n)).all (fun b => goodCell rows r bits table a (.ofNat n b))

theorem covered_of_table (rows : List (BitVec n)) (r bits : Nat) (table : Array Nat)
    (h : (List.range (2^n)).all (fun a => checkAt rows r bits table (.ofNat n a)) = true) :
    Covers rows r := by
  intro a b
  have ha := allBits (checkAt rows r bits table) h a
  have hb := allBits (goodCell rows r bits table a) ha b
  exact ⟨_, (of_decide_eq_true hb).1, _, (of_decide_eq_true hb).2⟩

end TorusCover
