module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.OpenEmbedding
public import TauCeti.AlgebraicTopology.Singular.MayerVietoris.Relative

/-!
# The local homology of a product with a line

The local homology of a space `X` at a point `x` is the relative singular homology
`H_k(X, X ∖ {x})` (`TauCeti.localHomology`). For a product with the real line there is an
isomorphism

`H_{k+1}(Y × ℝ, Y × ℝ ∖ {(y, t)}) ≅ H_k(Y, Y ∖ {y})`,

and `H_0(Y × ℝ, Y × ℝ ∖ {(y, t)}) = 0`. The proof is the relative Mayer–Vietoris sequence of the two
rays `{y} × (-∞, t]` and `{y} × [t, ∞)`. The local homology along a ray vanishes, because the ray
can be pushed off itself, and the local homology along the line `{y} × ℝ` is that of `Y` at `y`.

* `TopComb.LocalHomology.isoOfHomotopy`: homotopy equivalences of pairs `(X, X ∖ S)`.
* `TopComb.LocalHomology.isoProdReal`, `TopComb.LocalHomology.isZero_prod_real_zero`: the local
  homology of `Y × ℝ`.

The coefficients are an object of an abelian category with coproducts.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Set Topology TauCeti

universe w v u

namespace TopComb.LocalHomology

variable {A : Type u} [Category.{v} A] [HasCoproducts.{w} A] [Abelian A] (R : A)

section General

variable {M N : Type w} [TopologicalSpace M] [TopologicalSpace N]

/-- Local homology along equal sets. -/
def isoOfEq {S T : Set M} (h : S = T) (k : ℕ) : localHomology R S k ≅ localHomology R T k :=
  eqToIso (by rw [h])

theorem localHomologyMap_id_self {S : Set M} (h : ContinuousMap.id M ⁻¹' S ⊆ S) (k : ℕ) :
    localHomologyMap R (ContinuousMap.id M) h k = 𝟙 _ :=
  (localHomologyMap_id R h k).trans (localHomologyRestriction_refl R S k)

/-- **Homotopy equivalences of pairs.** Let `f : M → N` and `g : N → M` be maps with `f ⁻¹(T) ⊆ S`
and `g ⁻¹(S) ⊆ T`, and let the two composites be homotopic to the identities by homotopies that do
not move points of the complements into `S` and `T`. Then `H_k(M, M ∖ S) ≅ H_k(N, N ∖ T)`. -/
def isoOfHomotopy {S : Set M} {T : Set N} (f : C(M, N)) (g : C(N, M)) (hf : f ⁻¹' T ⊆ S)
    (hg : g ⁻¹' S ⊆ T) (F : (g.comp f).Homotopy (ContinuousMap.id M))
    (G : (f.comp g).Homotopy (ContinuousMap.id N))
    (hF : ∀ (τ : unitInterval) (y : M), y ∉ S → F (τ, y) ∉ S)
    (hG : ∀ (τ : unitInterval) (y : N), y ∉ T → G (τ, y) ∉ T) (k : ℕ) :
    localHomology R S k ≅ localHomology R T k where
  hom := localHomologyMap R f hf k
  inv := localHomologyMap R g hg k
  hom_inv_id := by
    rw [localHomologyMap_comp]
    exact (localHomologyMap_eq_of_homotopy R F hF _ (fun _ h => h) k).trans
      (localHomologyMap_id_self R _ k)
  inv_hom_id := by
    rw [localHomologyMap_comp]
    exact (localHomologyMap_eq_of_homotopy R G hG _ (fun _ h => h) k).trans
      (localHomologyMap_id_self R _ k)

/-- A homeomorphism identifies the local homology. -/
def isoOfHomeomorph (e : M ≃ₜ N) (x : M) (k : ℕ) :
    localHomology R {x} k ≅ localHomology R {e x} k where
  hom := localHomologyMap R (e : C(M, N)) (by
    intro y hy
    exact e.injective hy) k
  inv := localHomologyMap R (e.symm : C(N, M)) (by
    intro y hy
    exact e.symm_apply_eq.mp hy) k
  hom_inv_id := by
    rw [localHomologyMap_comp]
    exact (localHomologyMap_congr R (ContinuousMap.ext fun y => e.symm_apply_apply y) _ k).trans
      (localHomologyMap_id_self R _ k)
  inv_hom_id := by
    rw [localHomologyMap_comp]
    exact (localHomologyMap_congr R (ContinuousMap.ext fun y => e.apply_symm_apply y) _ k).trans
      (localHomologyMap_id_self R _ k)

/-- If the local homology along two closed sets vanishes, the connecting morphism of the relative
Mayer–Vietoris sequence is an isomorphism `H_{k+1}(M, M ∖ (S ∩ T)) ≅ H_k(M, M ∖ (S ∪ T))`. -/
def isoInterUnion {S T : Set M} (hS : IsClosed S) (hT : IsClosed T)
    (hS' : ∀ k, IsZero (localHomology R S k)) (hT' : ∀ k, IsZero (localHomology R T k)) (k : ℕ) :
    localHomology R (S ∩ T) (k + 1) ≅ localHomology R (S ∪ T) k :=
  have h (j : ℕ) : IsZero ((TopPair.ofSubset (Sᶜ : Set (TopCat.of M))).singularHomology R j ⊞
      (TopPair.ofSubset (Tᶜ : Set (TopCat.of M))).singularHomology R j) :=
    (biprod_isZero_iff _ _).2 ⟨hS' j, hT' j⟩
  have : IsIso (TopCat.relativeMayerVietorisδ R (X := TopCat.of M) hS.isOpen_compl hT.isOpen_compl
      (k + 1) k rfl) := by
    have h1 := (TopCat.relativeMayerVietoris_exact₁ R (X := TopCat.of M) hS.isOpen_compl
      hT.isOpen_compl (k + 1) k rfl).epi_f ((h k).eq_of_tgt _ _)
    have h2 := (TopCat.relativeMayerVietoris_exact₃ R (X := TopCat.of M) hS.isOpen_compl
      hT.isOpen_compl (k + 1) k rfl).mono_g ((h (k + 1)).eq_of_src _ _)
    exact isIso_of_mono_of_epi _
  eqToIso (by rw [localHomology, compl_inter]) ≪≫
    asIso (TopCat.relativeMayerVietorisδ R (X := TopCat.of M) hS.isOpen_compl hT.isOpen_compl
      (k + 1) k rfl) ≪≫ eqToIso (by rw [localHomology, compl_union])

theorem isZero_inter_zero {S T : Set M} (hS : IsZero (localHomology R S 0))
    (hT : IsZero (localHomology R T 0)) : IsZero (localHomology R (S ∩ T) 0) := by
  have h : IsZero ((TopPair.ofSubset (Sᶜ : Set (TopCat.of M))).singularHomology R 0 ⊞
      (TopPair.ofSubset (Tᶜ : Set (TopCat.of M))).singularHomology R 0) :=
    (biprod_isZero_iff _ _).2 ⟨hS, hT⟩
  have h1 := TopCat.epi_relativeMayerVietorisFromBiprod_zero R (X := TopCat.of M)
    (U := Sᶜ) (V := Tᶜ)
  have h2 := h.of_epi (TopCat.relativeMayerVietorisFromBiprod R (X := TopCat.of M) Sᶜ Tᶜ 0)
  rwa [localHomology, compl_inter]

end General

section Line

variable {Y : Type w} [TopologicalSpace Y]

/-- The local homology along a ray that can be pushed off itself vanishes. -/
theorem isZero_ray (y : Y) (c : ℝ) (hc : c = 1 ∨ c = -1) (k : ℕ) :
    IsZero (localHomology R {p : Y × ℝ | p.1 = y ∧ c * p.2 ≤ 0} k) := by
  have hcc : c * c = 1 := by rcases hc with rfl | rfl <;> norm_num
  let ρ : C(Y × ℝ, Y × ℝ) := ⟨fun p => (p.1, c * (|p.2| + 1)), by fun_prop⟩
  let H : (ContinuousMap.id (Y × ℝ)).Homotopy ρ :=
    { toFun := fun q => (q.2.1, (1 - (q.1 : ℝ)) * q.2.2 + q.1 * (c * (|q.2.2| + 1)))
      continuous_toFun := by fun_prop
      map_zero_left := fun p => by simp
      map_one_left := fun p => by simp [ρ] }
  refine TopPair.isZero_singularHomology_ofSubset_of_homotopy
    (S := {p : Y × ℝ | p.1 = y ∧ c * p.2 ≤ 0}ᶜ)
    (X := TopCat.of (Y × ℝ)) (ρ := TopCat.ofHom ρ) H ?_ ?_
    R k
  · intro τ p hp hq
    refine hp ⟨hq.1, ?_⟩
    by_contra! h
    have h1 : c * ((1 - (τ : ℝ)) * p.2 + τ * (c * (|p.2| + 1))) ≤ 0 := hq.2
    have h2 : c * ((1 - (τ : ℝ)) * p.2 + τ * (c * (|p.2| + 1))) =
        (1 - (τ : ℝ)) * (c * p.2) + τ * (|p.2| + 1) := by
      linear_combination (τ : ℝ) * (|p.2| + 1) * hcc
    rw [h2] at h1
    have h3 := τ.2.1
    have h4 : 0 ≤ 1 - (τ : ℝ) := sub_nonneg.mpr τ.2.2
    have h5 : 0 < |p.2| + 1 := by positivity
    rcases h3.eq_or_lt with h0 | h0
    · rw [← h0] at h1
      linarith
    · nlinarith [mul_pos h0 h5, mul_nonneg h4 h.le]
  · intro p hp
    have h1 : c * (c * (|p.2| + 1)) ≤ 0 := hp.2
    rw [← mul_assoc, hcc, one_mul] at h1
    linarith [abs_nonneg p.2]

/-- The local homology of `Y × ℝ` along the line over `y` is that of `Y` at `y`. -/
def isoLine (y : Y) (k : ℕ) :
    localHomology R {p : Y × ℝ | p.1 = y} k ≅ localHomology R {y} k :=
  isoOfHomotopy R (S := {p : Y × ℝ | p.1 = y}) (T := {y}) ⟨Prod.fst, continuous_fst⟩
    ⟨fun z => (z, 0), by fun_prop⟩ (fun _ h => h) (fun _ h => h)
    { toFun := fun q => (q.2.1, (q.1 : ℝ) * q.2.2)
      continuous_toFun := by fun_prop
      map_zero_left := fun p => by simp
      map_one_left := fun p => by simp }
    (ContinuousMap.Homotopy.refl _) (fun _ _ h => h) (fun _ _ h => h) k

variable [T1Space Y]

theorem isClosed_ray (y : Y) (c : ℝ) : IsClosed {p : Y × ℝ | p.1 = y ∧ c * p.2 ≤ 0} :=
  (isClosed_singleton.preimage continuous_fst).inter
    (isClosed_le (continuous_const.mul continuous_snd) continuous_const)

omit [TopologicalSpace Y] [T1Space Y] in
theorem ray_inter_ray (y : Y) : {p : Y × ℝ | p.1 = y ∧ 1 * p.2 ≤ 0} ∩
    {p : Y × ℝ | p.1 = y ∧ -1 * p.2 ≤ 0} = {(y, 0)} := by
  ext p
  constructor
  · rintro ⟨⟨h1, h2⟩, -, h3⟩
    exact Prod.ext h1 (le_antisymm (by linarith) (by linarith))
  · rintro rfl
    simp

omit [TopologicalSpace Y] [T1Space Y] in
theorem ray_union_ray (y : Y) : {p : Y × ℝ | p.1 = y ∧ 1 * p.2 ≤ 0} ∪
    {p : Y × ℝ | p.1 = y ∧ -1 * p.2 ≤ 0} = {p : Y × ℝ | p.1 = y} := by
  ext p
  constructor
  · rintro (h | h) <;> exact h.1
  · intro h
    rcases le_total p.2 0 with h' | h'
    · exact .inl ⟨h, by linarith⟩
    · exact .inr ⟨h, by linarith⟩

/-- The translation of the second factor of `Y × ℝ`. -/
def translate (t : ℝ) : Y × ℝ ≃ₜ Y × ℝ := (Homeomorph.refl Y).prodCongr (Homeomorph.addRight (-t))

omit [T1Space Y] in
theorem translate_apply (y : Y) (t : ℝ) : translate t (y, t) = (y, 0) := by simp [translate]

/-- **The local homology of `Y × ℝ`**: `H_{k+1}(Y × ℝ, Y × ℝ ∖ {(y, t)}) ≅ H_k(Y, Y ∖ {y})`. -/
def isoProdReal (y : Y) (t : ℝ) (k : ℕ) :
    localHomology R {((y, t) : Y × ℝ)} (k + 1) ≅ localHomology R {y} k :=
  isoOfHomeomorph R (translate t) (y, t) (k + 1) ≪≫
    isoOfEq R (by rw [translate_apply, ray_inter_ray]) (k + 1) ≪≫
    isoInterUnion R (isClosed_ray y 1) (isClosed_ray y (-1)) (isZero_ray R y 1 (.inl rfl))
      (isZero_ray R y (-1) (.inr rfl)) k ≪≫ isoOfEq R (ray_union_ray y) k ≪≫ isoLine R y k

omit [T1Space Y] in
/-- `H_0(Y × ℝ, Y × ℝ ∖ {(y, t)}) = 0`. -/
theorem isZero_prod_real_zero (y : Y) (t : ℝ) :
    IsZero (localHomology R {((y, t) : Y × ℝ)} 0) := by
  have h := isZero_inter_zero R (isZero_ray R y 1 (.inl rfl) 0) (isZero_ray R y (-1) (.inr rfl) 0)
  rw [ray_inter_ray, ← translate_apply y t] at h
  exact h.of_iso (isoOfHomeomorph R (translate t) (y, t) 0)

end Line

end TopComb.LocalHomology
