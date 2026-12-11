module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

@[expose] public section

/-! # Inscribed trapezoids, collinear triples, and the configuration test map -/

noncomputable section
namespace Trapezoid

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Four distinct parameters determine two parallel chords of the same orientation. -/
def InscribesTrapezoid {d n : ℕ} (f : E d → E n) : Prop :=
  ∃ u₁ v₁ u₂ v₂ : E d, [u₁,v₁,u₂,v₂].Nodup ∧
    ∃ t₁ t₂ : ℝ, 0 < t₁ ∧ 0 < t₂ ∧ t₁ • (f u₁ - f v₁) = t₂ • (f u₂ - f v₂)

/-- Three distinct parameters have collinear images. -/
def ThreeCollinear {d n : ℕ} (f : E d → E n) : Prop :=
  ∃ x₁ x₂ x₃ : E d, [x₁,x₂,x₃].Nodup ∧ Collinear ℝ {f x₁,f x₂,f x₃}

/-- The inscribed parallel chords have four noncollinear image points. -/
def InscribesNondegenerateTrapezoid {d n : ℕ} (f : E d → E n) : Prop :=
  ∃ u₁ v₁ u₂ v₂ : E d, [u₁,v₁,u₂,v₂].Nodup ∧ ¬ Collinear ℝ {f u₁,f v₁,f u₂,f v₂} ∧
    ∃ t₁ t₂ : ℝ, 0 < t₁ ∧ 0 < t₂ ∧ t₁ • (f u₁ - f v₁) = t₂ • (f u₂ - f v₂)

/-- A chord parameter records the weight and the ordered pair of input vectors. -/
abbrev Parameters (d : ℕ) := ℝ × E d × E d

/-- One weighted image chord in the test map. -/
def weightedChord {d n : ℕ} {Z : Type*} (f : E d → E n) (B : Z → E d → E d)
    (a : Parameters d) (z : Z) : E n :=
  a.1 • (f (a.2.1 + a.2.2 + B z (a.2.1 - a.2.2)) - f (a.2.1 + a.2.2 - B z (a.2.1 - a.2.2)))

/-- The test map Φ. Both the bilinear and trilinear constructions use the
same formula after the auxiliary sphere variables have been collected in Z. -/
def testMap {d n : ℕ} {Z : Type*} (f : E d → E n) (B : Z → E d → E d)
    (a b : Parameters d) (z : Z) : E n := weightedChord f B a z - weightedChord f B b z

/-- Allowing collinear parallel chords leaves the stated dichotomy unchanged. -/
theorem nondegenerate_or_collinear_iff {d n : ℕ} (f : E d → E n) :
    (InscribesNondegenerateTrapezoid f ∨ ThreeCollinear f) ↔
      (InscribesTrapezoid f ∨ ThreeCollinear f) := by
  constructor
  · rintro (⟨a,b,c,e,hn,_,chords⟩ | h)
    · exact Or.inl ⟨a,b,c,e,hn,chords⟩
    · exact Or.inr h
  · rintro (⟨a,b,c,e,hn,chords⟩ | h)
    · by_cases h : Collinear ℝ {f a,f b,f c,f e}
      · apply Or.inr
        refine ⟨a,b,c,?_,h.subset (by grind)⟩
        simp_all
      · exact Or.inl ⟨a,b,c,e,hn,h,chords⟩
    · exact Or.inr h

/-- The geometric conclusion pulls back along an injective linear inclusion of target spaces. -/
theorem dichotomy_of_linear_comp {d n N : ℕ} (f : E d → E n) (i : E n →ₗ[ℝ] E N)
    (hi : Function.Injective i) :
    (InscribesTrapezoid (i ∘ f) ∨ ThreeCollinear (i ∘ f)) →
      InscribesTrapezoid f ∨ ThreeCollinear f := by
  rintro (⟨a,b,c,e,hn,s,t,hs,ht,eq⟩ | ⟨a,b,c,hn,hc⟩)
  · refine Or.inl ⟨a,b,c,e,hn,s,t,hs,ht,hi ?_⟩
    simpa only [map_smul,map_sub,Function.comp_apply] using eq
  · refine Or.inr ⟨a,b,c,hn,?_⟩
    rw [collinear_iff_not_affineIndependent_set] at hc ⊢
    intro ha
    have eq : i.toAffineMap ∘ ![f a,f b,f c] = ![i (f a),i (f b),i (f c)] := by
      funext j
      fin_cases j <;> rfl
    exact hc (eq ▸ ha.map' i.toAffineMap hi)

end Trapezoid
