import Mathlib

open Matrix SimpleGraph Configuration

noncomputable def guoZhangLaplacianMean {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  (G.lapMatrix ℝ).trace / Fintype.card V

def guoZhangHasLaplacianGap {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (g : ℝ) : Prop :=
  IsLeast ((fun t => |t - guoZhangLaplacianMean G|) '' spectrum ℝ (G.lapMatrix ℝ)) g

def guoZhangIncidenceAdj {P L : Type*} [Membership P L] : (P ⊕ L) → (P ⊕ L) → Prop
  | .inl p, .inr l | .inr l, .inl p => p ∈ l
  | _, _ => False

def guoZhangIncidenceGraph {P L : Type*} [Membership P L] : SimpleGraph (P ⊕ L) where
  Adj := guoZhangIncidenceAdj
  symm := ⟨by rintro (p | l) (p' | l') h <;> exact h⟩
  loopless := ⟨by rintro (p | l) <;> exact id⟩

instance guoZhangIncidenceDecidable {P L : Type*} [Membership P L]
    [DecidableRel (fun (p : P) (l : L) => p ∈ l)] :
    DecidableRel (guoZhangIncidenceGraph (P := P) (L := L)).Adj
  | .inl p, .inr l | .inr l, .inl p => inferInstanceAs (Decidable (p ∈ l))
  | .inl _, .inl _ | .inr _, .inr _ => isFalse id

def wishpool_target_prop : Prop :=
  ∀ (P L V : Type) [Membership P L] [DecidableRel (fun (p : P) (l : L) => p ∈ l)]
    [Fintype P] [Fintype L] [DecidableEq P] [DecidableEq L] [ProjectivePlane P L]
    [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    let I := guoZhangIncidenceGraph (P := P) (L := L)
    G.Connected → 3 ≤ Fintype.card V →
    guoZhangLaplacianMean I = guoZhangLaplacianMean G →
    ∀ a b : ℝ, guoZhangHasLaplacianGap I a → guoZhangHasLaplacianGap G b → b ≤ a
