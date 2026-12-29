module

public import TopComb.AlgebraicHelly.ShatterPersistentRanks

/-! # Persistent rank transfer along spectral-sequence maps

Pull back the natural spectral filtration to the degree-zero input
spaces. The rank of the quotient leak at each step is bounded by the
rank of the corresponding incoming page map. This gives a single
linear-algebra theorem assembling the successive restriction argument.
-/

@[expose] public section
noncomputable section
open CategoryTheory Module

universe u v

namespace TopComb.AlgebraicHelly

variable {F : Type u} [Field F]

section Pullback

variable {A B P Q : Type v} [AddCommGroup A] [Module F A] [AddCommGroup B] [Module F B]
    [AddCommGroup P] [Module F P] [AddCommGroup Q] [Module F Q]

/-- Quotient by an inverse image of a subspace embeds into the target quotient. -/
def shatterComapQuotientEmbedding (b : B →ₗ[F] Q) (T : Submodule F Q) :
    (B ⧸ T.comap b) →ₗ[F] (Q ⧸ T) :=
  Submodule.liftQ _ (T.mkQ.comp b) (fun _ hx => (Submodule.Quotient.mk_eq_zero T).mpr hx)

theorem shatterComapQuotientEmbedding_injective (b : B →ₗ[F] Q) (T : Submodule F Q) :
    Function.Injective (shatterComapQuotientEmbedding b T) := by
  intro x y hxy
  obtain ⟨a,rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨c,rfl⟩ := Submodule.Quotient.mk_surjective _ y
  apply (Submodule.Quotient.eq _).mpr
  change b (a-c) ∈ T
  rw [map_sub]
  exact (Submodule.Quotient.eq T).mp hxy

/-- Pullback along commuting quotient-input maps does not enlarge a
quotient leak. -/
theorem shatter_rank_pullback_leak_le [Module.Finite F A] [Module.Finite F P]
    (f : A →ₗ[F] B) (a : A →ₗ[F] P) (b : B →ₗ[F] Q) (g : P →ₗ[F] Q)
    (h : b.comp f = g.comp a) (S : Submodule F P) (T : Submodule F Q) :
    finrank F (LinearMap.range ((T.comap b).mkQ.comp (f.comp (S.comap a).subtype))) ≤
      finrank F (LinearMap.range (T.mkQ.comp (g.comp S.subtype))) := by
  let a' : S.comap a →ₗ[F] S := a.restrict (fun _ hx => hx)
  let e := shatterComapQuotientEmbedding b T
  let leak := (T.comap b).mkQ.comp (f.comp (S.comap a).subtype)
  let leak' := T.mkQ.comp (g.comp S.subtype)
  have he : e.comp leak = leak'.comp a' := by
    ext x
    exact congrArg T.mkQ (LinearMap.congr_fun h x.1)
  have h₁ := shatter_rank_comp_injective leak e (shatterComapQuotientEmbedding_injective b T)
  rw [he] at h₁
  exact h₁.symm.le.trans (shatter_rank_comp_le_left _ _)

end Pullback

section SpectralChain

variable {ι : Type*} {c : ℤ → ComplexShape ι} {r₀ : ℤ}
    {V : ℕ → Type v} [∀ n, AddCommGroup (V n)] [∀ n, Module F (V n)]
    [∀ n, Module.Finite F (V n)]
    {W : Type v} [AddCommGroup W] [Module F W]

variable (E : ℕ → SpectralSequence (ModuleCat.{v} F) c r₀)
    (i : ι) (hz : ∀ n, ShatterNoOutgoing (E n) i)
    (q : ∀ n, V n →ₗ[F] ((E n).page r₀ le_rfl).X i)

/-- The inverse image of the natural spectral filtration at each successive
stage. -/
def shatterStageSubmodule (n : ℕ) : Submodule F (V n) :=
  (shatterFiltration (E n) i (hz n) n).comap (q n)

variable (φ : ∀ n, E (n+1) ⟶ E n) (f : ∀ n,V (n+1) →ₗ[F] V n)
    (hcomm : ∀ n, (q n).comp (f n) =
      (((φ n).hom r₀ le_rfl).f i).hom.comp (q (n+1)))

include hcomm in
/-- One quotient leak is bounded by the rank of the incoming page map of
the spectral morphism. -/
theorem shatter_stage_leak_rank_le (n : ℕ)
    [Module.Finite F (((E (n+1)).page r₀ le_rfl).X i)]
    [Module.Finite F (((E (n+1)).page (shatterPageNumber r₀ n) (shatterPageNumber_ge _ _)).X
      ((c (shatterPageNumber r₀ n)).prev i))] :
    finrank F (LinearMap.range ((shatterStageSubmodule E i hz q n).mkQ.comp
      ((f n).comp (shatterStageSubmodule E i hz q (n+1)).subtype))) ≤
      finrank F (LinearMap.range (((φ n).hom (shatterPageNumber r₀ n)
        (shatterPageNumber_ge _ _)).f ((c (shatterPageNumber r₀ n)).prev i)).hom) := by
  have h₁ := shatter_rank_pullback_leak_le (f n) (q (n+1)) (q n)
    (((φ n).hom r₀ le_rfl).f i).hom (hcomm n)
    (shatterFiltration (E (n+1)) i (hz (n+1)) (n+1))
    (shatterFiltration (E n) i (hz n) n)
  have h₂ := shatter_rank_leak_le_grade (((φ n).hom r₀ le_rfl).f i).hom
    (shatterFiltration (E (n+1)) i (hz (n+1)) n)
    (shatterFiltration (E (n+1)) i (hz (n+1)) (n+1))
    (shatterFiltration (E n) i (hz n) n)
    (shatterFiltration (E n) i (hz n) (n+1))
    (shatterFiltration_succ_mono _ _ _ _)
    (shatterFiltration_succ_mono _ _ _ _)
    (fun _ hx => shatterFiltration_natural (hz := hz (n+1)) (hz' := hz n) (φ n) n hx)
    (fun _ hx => shatterFiltration_natural (hz := hz (n+1)) (hz' := hz n) (φ n) (n+1) hx)
  have h₃ := shatterGradeMap_rank_le (hz := hz (n+1)) (hz' := hz n) (φ n) n
  exact h₁.trans (h₂.trans h₃)

omit [∀ n, Module.Finite F (V n)] in
/-- If the bottom entries have reached zero at the initial stage of the
descending transfer, its entire input space lies in the pulled-back filtration. -/
theorem shatterStageSubmodule_eq_top (n : ℕ)
    [Subsingleton (((E n).page (shatterPageNumber r₀ n) (shatterPageNumber_ge _ _)).X i)] :
    shatterStageSubmodule E i hz q n = ⊤ := by
  apply top_unique
  intro x _
  exact Subsingleton.elim _ _

include hcomm in
/-- Persistent rank theorem for a chain of spectral sequences.
The incoming-map bound may be taken on the initial page rather than on
the later page, by homology rank monotonicity. -/
theorem shatter_spectral_transfer_rank_restrict_le (last : V 0 →ₗ[F] W) (n : ℕ)
    (hfinite : ∀ k s (hs : r₀ ≤ s) j, Module.Finite F (((E k).page s hs).X j)) :
    finrank F (LinearMap.range ((shatterPersistentComposite f last n).comp
      (shatterStageSubmodule E i hz q n).subtype)) ≤
      finrank F (LinearMap.range (last.comp (shatterStageSubmodule E i hz q 0).subtype)) +
      ∑ j ∈ Finset.range n,
        finrank F (LinearMap.range (((φ j).hom r₀ le_rfl).f
          ((c (shatterPageNumber r₀ j)).prev i)).hom) := by
  let S := shatterStageSubmodule E i hz q
  have h := shatter_persistent_rank_le f last S n
  apply h.trans
  apply Nat.add_le_add_left
  apply Finset.sum_le_sum
  intro j hj
  let := hfinite (j+1) r₀ le_rfl i
  let := hfinite (j+1) (shatterPageNumber r₀ j) (shatterPageNumber_ge _ _)
    ((c (shatterPageNumber r₀ j)).prev i)
  apply (shatter_stage_leak_rank_le E i hz q φ f hcomm j).trans
  let index := (c (shatterPageNumber r₀ j)).prev i
  let rankAt (s : ℤ) := if hs : r₀ ≤ s then
    finrank F (LinearMap.range (((φ j).hom s hs).f index).hom) else 0
  have hh := shatter_rank_spectral_le (φ j) r₀ le_rfl index
    (fun s hs => hfinite (j+1) s hs _) j
  have hj' : r₀ ≤ r₀+j := by omega
  have hh' : rankAt (r₀+j) ≤ rankAt r₀ := by simpa [rankAt,hj'] using hh
  have hfin : rankAt (shatterPageNumber r₀ j) ≤ rankAt r₀ :=
    (congrArg rankAt (shatterPageNumber_eq r₀ j)).trans_le hh'
  simp only [rankAt,dite_eq_left (shatterPageNumber_ge r₀ j),dite_eq_left le_rfl] at hfin
  exact hfin

include hcomm in
/-- Persistent rank theorem for a chain of spectral sequences.
The incoming-map bound may be taken on the initial page rather than on
the later page, by homology rank monotonicity. -/
theorem shatter_spectral_transfer_rank_le (last : V 0 →ₗ[F] W) (n : ℕ)
    (hfinite : ∀ k s (hs : r₀ ≤ s) j, Module.Finite F (((E k).page s hs).X j))
    (hzero : Subsingleton (((E n).page (shatterPageNumber r₀ n) (shatterPageNumber_ge _ _)).X i)) :
    finrank F (LinearMap.range (shatterPersistentComposite f last n)) ≤
      finrank F (LinearMap.range (last.comp (shatterStageSubmodule E i hz q 0).subtype)) +
      ∑ j ∈ Finset.range n,
        finrank F (LinearMap.range (((φ j).hom r₀ le_rfl).f
          ((c (shatterPageNumber r₀ j)).prev i)).hom) := by
  let := hzero
  have h := shatter_spectral_transfer_rank_restrict_le E i hz q φ f hcomm last n hfinite
  have htop : shatterStageSubmodule E i hz q n = ⊤ := shatterStageSubmodule_eq_top E i hz q n
  have hsurj : Function.Surjective (shatterStageSubmodule E i hz q n).subtype := by
    intro x
    exact ⟨⟨x,by rw [htop]; trivial⟩,rfl⟩
  rwa [shatter_range_comp_surjective _ _ hsurj] at h

include hz in
/-- The composed transfer including the final multiplication rank bound,
with commuting maps at every stage. -/
theorem shatter_spectral_transfer_rank_mul {A B : Type v}
    [AddCommGroup A] [Module F A] [Module.Finite F A]
    [AddCommGroup B] [Module F B] {t : ℕ}
    (last : V 0 →ₗ[F] W) (lower : A →ₗ[F] B)
    (μ : Fin t → A →ₗ[F] V 0) (ν : Fin t → B →ₗ[F] W)
    (hmul : ∀ j, last.comp (μ j) = (ν j).comp lower)
    (hker : LinearMap.ker (q 0) ≤ ⨆ j, LinearMap.range (μ j)) (n : ℕ)
    (hfinite : ∀ k s (hs : r₀ ≤ s) j, Module.Finite F (((E k).page s hs).X j))
    (hzero : Subsingleton (((E n).page (shatterPageNumber r₀ n) (shatterPageNumber_ge _ _)).X i))
    (hcomm' : ∀ n, (q n).comp (f n) =
      (((φ n).hom r₀ le_rfl).f i).hom.comp (q (n+1))) :
    finrank F (LinearMap.range (shatterPersistentComposite f last n)) ≤
      t * finrank F (LinearMap.range lower) +
      ∑ j ∈ Finset.range n,
        finrank F (LinearMap.range (((φ j).hom r₀ le_rfl).f
          ((c (shatterPageNumber r₀ j)).prev i)).hom) := by
  have hh := shatter_spectral_transfer_rank_le E i hz q φ f hcomm' last n hfinite hzero
  apply hh.trans
  apply Nat.add_le_add_right
  apply shatter_rank_final_multiplication lower last μ ν hmul
  have he : shatterStageSubmodule E i hz q 0 = LinearMap.ker (q 0) := by
    rw [shatterStageSubmodule,shatterFiltration_zero,LinearMap.ker]
  rw [he]
  exact hker

include hz in
/-- The exact open-source version of the transfer: a source morphism
need only have zero at its own later page, not at the first finite-diagram
stage. Its image lies in the appropriate pulled-back filtration by
naturality. -/
theorem shatter_spectral_transfer_source_rank_mul {X A B : Type v}
    [AddCommGroup X] [Module F X]
    [AddCommGroup A] [Module F A] [Module.Finite F A]
    [AddCommGroup B] [Module F B] {t : ℕ}
    (last : V 0 →ₗ[F] W) (lower : A →ₗ[F] B)
    (μ : Fin t → A →ₗ[F] V 0) (ν : Fin t → B →ₗ[F] W)
    (hmul : ∀ j, last.comp (μ j) = (ν j).comp lower)
    (hker : LinearMap.ker (q 0) ≤ ⨆ j, LinearMap.range (μ j)) (n : ℕ)
    (hfinite : ∀ k s (hs : r₀ ≤ s) j, Module.Finite F (((E k).page s hs).X j))
    (source : SpectralSequence (ModuleCat.{v} F) c r₀)
    (hsrc : ShatterNoOutgoing source i) (ψ : source ⟶ E n)
    (pre : X →ₗ[F] V n) (qsrc : X →ₗ[F] (source.page r₀ le_rfl).X i)
    (hpre : (q n).comp pre = ((ψ.hom r₀ le_rfl).f i).hom.comp qsrc)
    (hzero : Subsingleton ((source.page (shatterPageNumber r₀ n) (shatterPageNumber_ge _ _)).X i))
    (hcomm' : ∀ n, (q n).comp (f n) =
      (((φ n).hom r₀ le_rfl).f i).hom.comp (q (n+1))) :
    finrank F (LinearMap.range ((shatterPersistentComposite f last n).comp pre)) ≤
      t * finrank F (LinearMap.range lower) +
      ∑ j ∈ Finset.range n,
        finrank F (LinearMap.range (((φ j).hom r₀ le_rfl).f
          ((c (shatterPageNumber r₀ j)).prev i)).hom) := by
  let S := shatterStageSubmodule E i hz q
  have hpreS (x : X) : pre x ∈ S n := by
    change q n (pre x) ∈ shatterFiltration (E n) i (hz n) n
    have hx : qsrc x ∈ shatterFiltration source i hsrc n := hzero.elim _ _
    change ((q n).comp pre) x ∈ _
    rw [hpre]
    exact shatterFiltration_natural (hz := hsrc) (hz' := hz n) ψ n hx
  let pre' : X →ₗ[F] S n := pre.codRestrict _ hpreS
  have hcomp : (shatterPersistentComposite f last n).comp pre =
      ((shatterPersistentComposite f last n).comp (S n).subtype).comp pre' := rfl
  rw [hcomp]
  apply (shatter_rank_comp_le_left _ _).trans
  have hh := shatter_spectral_transfer_rank_restrict_le E i hz q φ f hcomm' last n hfinite
  apply hh.trans
  apply Nat.add_le_add_right
  apply shatter_rank_final_multiplication lower last μ ν hmul
  have he : shatterStageSubmodule E i hz q 0 = LinearMap.ker (q 0) := by
    rw [shatterStageSubmodule,shatterFiltration_zero,LinearMap.ker]
  rw [he]
  exact hker

end SpectralChain

end TopComb.AlgebraicHelly
