module

public import TopComb.SquareFix.Flat
public import TopComb.SquareFix.Scale

/-!
# Flattening near grid levels

A continuous family of board maps preserves separation and sends
points sufficiently close to the cubical subspace into that subspace.
-/

@[expose] public section

noncomputable section

open TopComb.SquareSnap unitInterval
open scoped Classical

namespace TopComb.SquareFix

variable {n w h : ℕ}

/-- Flatten all the coordinates with the same width. -/
def flatten (n w h : ℕ) : C(I × Board n w h, Board n w h) where
  toFun u := ⟨fun i => (flat w (width u) (u.2.val i).1,flat h (width u) (u.2.val i).2),
    fun _ => ⟨flat_bounds _ _ _,flat_bounds _ _ _⟩,fun i j hij => by
      obtain ⟨⟨a,b⟩,⟨c,d⟩⟩ := u.2.property.1 i
      obtain ⟨⟨e,f⟩,⟨g,k⟩⟩ := u.2.property.1 j
      obtain ⟨hl,hu⟩ := width_bounds u
      exact (u.2.property.2 i j hij).imp (flat_step hl hu a f)
        (Or.imp (flat_step hl hu e b) (Or.imp (flat_step hl hu c k) (flat_step hl hu g d)))⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    have hv : Continuous (fun u : I × Board n w h => u.2.val i) :=
      (continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)
    exact (flat_continuous w width_continuous hv.fst (fun u => (width_bounds u).2)).prodMk
      (flat_continuous h width_continuous hv.snd (fun u => (width_bounds u).2))

theorem unchanged {u : I × Board n w h} (hu : width u = 0) : flatten n w h u = u.2 := by
  apply Subtype.ext
  funext i
  obtain ⟨⟨a,b⟩,⟨c,d⟩⟩ := u.2.property.1 i
  exact Prod.ext (hu.symm ▸ flat_zero a b : flat w (width u) _ = _)
    (hu.symm ▸ flat_zero c d : flat h (width u) _ = _)

theorem flat_perm (x : Board n w h) (t : I) (e : Equiv.Perm (Fin n)) :
    flatten n w h (t,relabelB e x) = relabelB e (flatten n w h (t,x)) := by
  apply Subtype.ext
  funext i
  simp only [flatten,ContinuousMap.coe_mk,width_perm]
  rfl

theorem aligned {w : ℕ} {d x y a b : ℝ} (hd : 0 ≤ d) (hu : d ≤ 1/4)
    (hx : dist x a ≤ d) (hy : dist y b ≤ d) (hb : b ≤ w) (hg : GridSep a b) :
    GridSep (flat w d x) (flat w d y) := by
  obtain ⟨i,hi,he⟩ := hg
  rw [Real.dist_eq,abs_le] at hx hy
  have hl : i < w := by exact_mod_cast he.trans hb
  exact ⟨i,flat_gap hd hu hl (by linarith) (by linarith)⟩

theorem near_flat (x : Board n w h) (hx : radius x < 1/4) :
    ∃ y : Discrete n w h, flatten n w h (1,x) = inclusion n w h y := by
  obtain ⟨z,hz⟩ := near x hx
  let a := flatten n w h (1,x)
  refine ⟨⟨a.val,a.property.1,?_⟩,rfl⟩
  intro i j hij
  obtain ⟨⟨_,b⟩,⟨_,d⟩⟩ := z.property.1 i
  obtain ⟨⟨_,f⟩,⟨_,k⟩⟩ := z.property.1 j
  have hv (l : Fin n) := hz l
  simp only [Prod.dist_eq,max_le_iff] at hv
  obtain ⟨hl,hu⟩ := radius_bounds x
  obtain ⟨u,v⟩ := hv i
  obtain ⟨r,s⟩ := hv j
  simp only [a,flatten,ContinuousMap.coe_mk,last]
  exact (z.property.2 i j hij).imp (aligned hl hu u r f)
    (Or.imp (aligned hl hu r u b) (Or.imp (aligned hl hu v s k) (aligned hl hu s v d)))

end TopComb.SquareFix
