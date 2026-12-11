module

public import Trapezoid.Regular
public import Mathlib.Data.Fin.VecNotation

@[expose] public section

/-! # Affine 3-regularity excludes both configurations in the trapezoid theorem -/

noncomputable section
namespace Trapezoid

variable {d n k : ℕ}

/-- Extend any smaller configuration by a fresh source point. -/
theorem IsAffRegular.pred {f : E d → E n} (h : IsAffRegular (k+1) f) (hd : 1 ≤ d) :
    IsAffRegular k f := by
  have := infinite_space hd
  refine ⟨h.1, fun xs inj => ?_⟩
  obtain ⟨p, hp⟩ := (Set.finite_range xs).exists_notMem
  have ind := h.2 (Fin.cons p xs) (Fin.cons_injective_of_injective hp inj)
  simpa [Function.comp_def] using ind.comp_embedding (Fin.succEmb _)

theorem IsAffRegular.injective_one {f : E d → E n} (h : IsAffRegular 1 f) : Function.Injective f := by
  intro a b eq
  by_contra hab
  have xs : Function.Injective (![a,b] : Fin 2 → E d) := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp_all
    grind
  have hi : (0 : Fin 2) = 1 := (h.2 ![a,b] xs).injective eq
  exact Fin.zero_ne_one hi

/-- Four distinct points determining parallel chords have an explicit affine dependence. -/
theorem IsAffRegular.not_inscribesTrapezoid {f : E d → E n} (h : IsAffRegular 3 f) :
    ¬ InscribesTrapezoid f := by
  rintro ⟨a,b,c,e, distinct,t,s,ht,_,chords⟩
  have xs : Function.Injective (![a,b,c,e] : Fin 4 → E d) := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp_all <;> grind
  let w : Fin 4 → ℝ := ![t,-t,-s,s]
  have zeroSum : ∑ i, w i = 0 := by simp [w, Fin.sum_univ_succ]
  have zeroVector : ∑ i, w i • (f ∘ ![a,b,c,e]) i = 0 := by
    calc
      _ = t • (f a - f b) - s • (f c - f e) := by
        simp [w, Fin.sum_univ_succ]
        module
      _ = 0 := sub_eq_zero.mpr chords
  have hz := affineIndependent_iff.mp (h.2 ![a,b,c,e] xs) Finset.univ w zeroSum zeroVector 0 (Finset.mem_univ _)
  exact ht.ne' hz

/-- Extending a collinear triple to a four-point configuration contradicts affine 3-regularity. -/
theorem IsAffRegular.not_threeCollinear {f : E d → E n} (h : IsAffRegular 3 f) (hd : 1 ≤ d) :
    ¬ ThreeCollinear f := by
  rintro ⟨a,b,c,distinct,hcol⟩
  have xs : Function.Injective (![a,b,c] : Fin 3 → E d) := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp_all <;> grind
  have hi := (h.pred hd).2 ![a,b,c] xs
  apply affineIndependent_iff_not_collinear_set.mp _ hcol
  convert hi using 1
  ext i
  fin_cases i <;> rfl

/-- A uniform obstruction up to dimension `q` to avoiding trapezoids and collinear triples
rules out 4-regular maps up to dimension `q+1`. -/
theorem cor11_of_trapezoid {q : ℕ} (hd : 1 ≤ d) (hn : n ≤ q+1)
    (obstruction : ∀ m ≤ q, ∀ f : E d → E m, Continuous f → Function.Injective f →
      InscribesTrapezoid f ∨ ThreeCollinear f) : ¬ ∃ f : E d → E n, IsKRegular 4 f := by
  rintro ⟨f,hf⟩
  cases n with
  | zero =>
    have := infinite_space hd
    let x : Fin 4 → E d := fun i => Infinite.natEmbedding (E d) i.val
    have hx : Function.Injective x := (Infinite.natEmbedding (E d)).injective.comp Fin.val_injective
    exact (hf.2 x hx).ne_zero 0 (Subsingleton.elim _ _)
  | succ n =>
    obtain ⟨g, hg⟩ := (lemma10 (d := d) (k := 4) (n := n+1) (by decide) (by omega)).mp ⟨f,hf⟩
    rcases obstruction n (by omega) g hg.1 (((hg.pred hd).pred hd).injective_one) with ht | hc
    · exact hg.not_inscribesTrapezoid ht
    · exact hg.not_threeCollinear hd hc

end Trapezoid
