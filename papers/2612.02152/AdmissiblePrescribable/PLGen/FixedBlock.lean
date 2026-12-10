module

public import AdmissiblePrescribable.PLGen.Coords
public import AdmissiblePrescribable.PLGen.LowerBound
public import AdmissiblePrescribable.RelCore.Deduction
public import AdmissiblePrescribable.PLTop.PLVocab

@[expose] public section

/-!
# Blocks of fixed carriers ((GP-fix) of `RelCore/Deduction.lean`)

`fixed_block_bound`: let `t b` (`b ∈ β`, at least two) be distinct simplices of a complex, each
inside `A` and inside a cell `C (kb b)`, with `h` affine and injective on each. If the open cones
of the lifted images `(h v, 1)`, `v ∈ t b`, share a point, then `GPOn C n h A` bounds the
intersection of their spans:
`dim ⋂_b span (h(t b), 1) + #β · d ≤ ∑_b n (kb b) + 1 + d`.

Proof. Normalize the common point to last coordinate `1`. The points of `W = ⋂ span` with last
coordinate `1` near it have positive coordinates in every `t b`; the corresponding tuple of points
`z b ∈ t b` with `h(z b)` the common image lies in the multiple-point set of `h` on `A`. This is an
injective affine image of an open subset of an affine space of dimension `dim W - 1`, so
`finrank_le_of_dimLE` applies.
-/

noncomputable section

open Set Finset Module Geometry

namespace AdmissiblePrescribable.PLGen

open PLApprox (liftw)

variable {M d : ℕ}

local notation "𝔼" => Fin M → ℝ

/-- The last coordinate as a linear functional. -/
abbrev lastL (d : ℕ) : (Fin (d + 1) → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj (Fin.last d)

theorem liftw_last (y : Fin d → ℝ) (s : ℝ) : liftw y s (Fin.last d) = s := by
  simp [liftw]

theorem liftw_init (x : Fin (d + 1) → ℝ) (hx : x (Fin.last d) = 1) :
    liftw (fun i => x (Fin.castSucc i)) 1 = x :=
  (RelCore.eq_liftw_of_last hx).symm

/-- **Blocks of fixed carriers.** -/
theorem fixed_block_bound {ι : Type*} {C : ι → Set 𝔼} {n : ι → ℕ} {A : Set 𝔼}
    {h : 𝔼 → Fin d → ℝ} (hgpA : GPOn C n h A) {K : SimplicialComplex ℝ 𝔼}
    {β : Type*} [Fintype β] [DecidableEq β] (t : β → Finset 𝔼) (ht : ∀ b, t b ∈ K.faces)
    (htinj : Function.Injective t) (kb : β → ι)
    (htC : ∀ b, convexHull ℝ (t b : Set 𝔼) ⊆ C (kb b))
    (htA : ∀ b, convexHull ℝ (t b : Set 𝔼) ⊆ A)
    (Aff : β → 𝔼 →ᵃ[ℝ] (Fin d → ℝ)) (hAff : ∀ b, EqOn h (Aff b) (convexHull ℝ (t b : Set 𝔼)))
    (hinj : ∀ b, InjOn h (convexHull ℝ (t b : Set 𝔼))) (h2 : 2 ≤ Fintype.card β)
    {w : Fin (d + 1) → ℝ}
    (hw : ∀ b, w ∈ RelCore.openCone (fun v => liftw (h v) 1) (t b)) :
    finrank ℝ ↥(⨅ b, Submodule.span ℝ ((fun v => liftw (h v) 1) '' (t b : Set 𝔼))) +
        Fintype.card β * d ≤ ∑ b, n (kb b) + 1 + d := by
  classical
  set y : 𝔼 → Fin (d + 1) → ℝ := fun v => liftw (h v) 1 with hy
  have hyAff : ∀ b, ∀ v ∈ t b, y v = liftw (Aff b v) 1 := fun b v hv => by
    rw [hy]; simp only; rw [hAff b (subset_convexHull ℝ _ hv)]
  -- coordinates in each simplex
  have hind : ∀ b, LinearIndependent ℝ fun v : ↥(t b) => y v := by
    intro b
    have hli := linearIndependent_lift (K.indep (ht b)) (A := Aff b) (by
      rw [Subtype.range_coe]
      exact fun x hx x' hx' hxx' => hinj b hx hx' (by rw [hAff b hx, hAff b hx', hxx']))
    have he : (fun v : ↥(t b) => y v) = fun v : ↥(t b) => liftw (Aff b (v : 𝔼)) 1 :=
      funext fun v => hyAff b v v.2
    rw [he]; exact hli
  let Sb : β → Submodule ℝ (Fin (d + 1) → ℝ) := fun b =>
    Submodule.span ℝ (Set.range fun v : ↥(t b) => y v)
  have hSb : ∀ b, Sb b = Submodule.span ℝ (y '' (t b : Set 𝔼)) := fun b => by
    simp only [Sb]; congr 1; ext x; simp
  let bb : ∀ b, Basis ↥(t b) ℝ ↥(Sb b) := fun b => Basis.span (hind b)
  have hbb : ∀ b (v : ↥(t b)), ((bb b v : ↥(Sb b)) : Fin (d + 1) → ℝ) = y v := fun b v =>
    Basis.coe_span_apply (hind b) v
  have hsum : ∀ b (x : ↥(Sb b)), (x : Fin (d + 1) → ℝ) = ∑ v, (bb b).equivFun x v • y v :=
    fun b x => by
      conv_lhs => rw [← (bb b).sum_equivFun x]
      rw [Submodule.coe_sum]
      exact Finset.sum_congr rfl fun v _ => by rw [Submodule.coe_smul, hbb]
  set W := ⨅ b, Sb b with hW
  -- the common point
  have hβne : Nonempty β := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨b₀⟩ := hβne
  choose a ha hwa using hw
  have hwS : ∀ b, w ∈ Sb b := fun b => by
    rw [hSb, hwa b]
    exact Submodule.sum_mem _ fun v hv => Submodule.smul_mem _ _ (Submodule.subset_span ⟨v, hv, rfl⟩)
  have hwlast : ∀ b, w (Fin.last d) = ∑ v ∈ t b, a b v := fun b => by
    rw [hwa b, Finset.sum_apply]
    simp [hy, liftw_last]
  have hspos : 0 < w (Fin.last d) := by
    rw [hwlast b₀]
    exact Finset.sum_pos (fun v hv => ha b₀ v hv) (K.nonempty_of_mem_faces (ht b₀))
  set s := w (Fin.last d)
  set w₁ := s⁻¹ • w with hw₁
  have hw₁S : ∀ b, w₁ ∈ Sb b := fun b => Submodule.smul_mem _ _ (hwS b)
  have hw₁W : w₁ ∈ W := (Submodule.mem_iInf _).2 hw₁S
  have hw₁last : w₁ (Fin.last d) = 1 := by
    rw [hw₁, Pi.smul_apply, smul_eq_mul]
    exact inv_mul_cancel₀ hspos.ne'
  -- the parameter space
  set Q := W ⊓ LinearMap.ker (lastL d) with hQ
  have hQb : ∀ b, Q ≤ Sb b := fun b => inf_le_left.trans (iInf_le _ b)
  let cu : ∀ b, ↥Q →ₗ[ℝ] (↥(t b) → ℝ) := fun b =>
    (bb b).equivFun.toLinearMap ∘ₗ Submodule.inclusion (hQb b)
  let c0 : ∀ b, ↥(t b) → ℝ := fun b => (bb b).equivFun ⟨w₁, hw₁S b⟩
  have hc : ∀ b (u : ↥Q), c0 b + cu b u =
      (bb b).equivFun ⟨w₁ + u, Submodule.add_mem _ (hw₁S b) (hQb b u.2)⟩ := fun b u => by
    rw [show (⟨w₁ + u, Submodule.add_mem _ (hw₁S b) (hQb b u.2)⟩ : ↥(Sb b)) =
      ⟨w₁, hw₁S b⟩ + Submodule.inclusion (hQb b) u from rfl, map_add]
    rfl
  -- coordinates of `w₁`
  have hc0 : ∀ b v, c0 b v = a b v / s := by
    intro b
    have : (bb b).equivFun.symm (fun v : ↥(t b) => a b v / s) = ⟨w₁, hw₁S b⟩ := by
      apply Subtype.ext
      rw [Basis.equivFun_symm_apply, Submodule.coe_sum]
      simp only [Submodule.coe_smul, hbb]
      rw [hw₁, hwa b, Finset.smul_sum, ← Finset.sum_coe_sort (t b)]
      exact Finset.sum_congr rfl fun v _ => by rw [smul_smul, div_eq_inv_mul]
    intro v
    simp only [c0, ← this, LinearEquiv.apply_symm_apply]
  -- the points
  let ptL : ∀ b, (↥(t b) → ℝ) →ₗ[ℝ] 𝔼 := fun b => Fintype.linearCombination ℝ fun v : ↥(t b) => (v : 𝔼)
  have hptL : ∀ b c, ptL b c = ∑ v, c v • (v : 𝔼) := fun b c => Fintype.linearCombination_apply _ _ _
  -- the lift of a point is the parameter
  have hlift : ∀ b (u : ↥Q), (∑ v, (c0 b + cu b u) v = 1) ∧
      liftw (Aff b (ptL b (c0 b + cu b u))) 1 = w₁ + u := by
    intro b u
    have hx := hsum b ⟨w₁ + u, Submodule.add_mem _ (hw₁S b) (hQb b u.2)⟩
    rw [← hc] at hx
    simp only at hx
    have hx' : w₁ + (u : Fin (d + 1) → ℝ) =
        liftw (∑ v : ↥(t b), (c0 b + cu b u) v • Aff b v) (∑ v, (c0 b + cu b u) v) := by
      rw [hx, ← liftw_sum]
      exact Finset.sum_congr rfl fun v _ => by rw [hyAff b v v.2]
    have hone : ∑ v, (c0 b + cu b u) v = 1 := by
      have := congrFun hx' (Fin.last d)
      rw [liftw_last, Pi.add_apply, hw₁last] at this
      have hu : (u : Fin (d + 1) → ℝ) (Fin.last d) = 0 := (LinearMap.mem_ker.1 u.2.2)
      rw [hu, add_zero] at this
      exact this.symm
    refine ⟨hone, ?_⟩
    rw [hptL, affine_sum (Aff b) univ _ (fun v : ↥(t b) => (v : 𝔼)) hone, hx', hone]
  -- the affine map to tuples of points
  set m' := Fintype.card β
  let e : Fin m' ≃ β := (Fintype.equivFin β).symm
  let linF : ↥Q →ₗ[ℝ] (Fin m' → 𝔼) := LinearMap.pi fun i => ptL (e i) ∘ₗ cu (e i)
  let F : ↥Q →ᵃ[ℝ] (Fin m' → 𝔼) :=
    linF.toAffineMap + AffineMap.const ℝ ↥Q (fun i => ptL (e i) (c0 (e i)))
  have hF : ∀ u i, F u i = ptL (e i) (c0 (e i) + cu (e i) u) := fun u i => by
    show ptL (e i) (cu (e i) u) + ptL (e i) (c0 (e i)) = _
    rw [map_add, add_comm]
  have hFinj : Function.Injective F := by
    intro u u' huu
    have h1 := congrFun huu ((Fintype.equivFin β) b₀)
    rw [hF, hF] at h1
    have e1 := (hlift (e ((Fintype.equivFin β) b₀)) u).2
    have e2 := (hlift (e ((Fintype.equivFin β) b₀)) u').2
    rw [h1, e2] at e1
    exact Subtype.ext (add_left_cancel e1.symm)
  -- the open set of positive coordinates
  let O : Set ↥Q := ⋂ b, ⋂ v : ↥(t b), {u | 0 < c0 b v + cu b u v}
  have hO : IsOpen O := by
    refine isOpen_iInter_of_finite fun b => isOpen_iInter_of_finite fun v => ?_
    have hcont : Continuous fun u : ↥Q => cu b u v :=
      ((LinearMap.proj v).comp (cu b)).continuous_of_finiteDimensional
    exact isOpen_lt continuous_const (continuous_const.add hcont)
  have h0O : (0 : ↥Q) ∈ O := by
    simp only [O, Set.mem_iInter, Set.mem_ofPred_eq, map_zero, Pi.zero_apply, add_zero]
    intro b v
    rw [hc0]
    exact div_pos (ha b v v.2) hspos
  -- the image lies in the multiple-point set of `h` on `A`
  have himg : F '' O ⊆ multiSet C h A (kb ∘ e) := by
    rintro _ ⟨u, hu, rfl⟩
    have hpos : ∀ b v, 0 < (c0 b + cu b u) v := fun b v => by
      simpa using Set.mem_iInter.1 (Set.mem_iInter.1 hu b) v
    -- each point lies in the open simplex
    have hopen : ∀ b, ptL b (c0 b + cu b u) ∈ openS (t b) := by
      intro b
      rw [mem_openS_iff (K.indep (ht b))]
      refine ⟨fun v => if hv : v ∈ t b then (c0 b + cu b u) ⟨v, hv⟩ else 0,
        fun v hv => by simpa [hv] using hpos b ⟨v, hv⟩, ?_, ?_⟩
      · rw [← (hlift b u).1, ← Finset.sum_coe_sort (t b)]; simp
      · rw [hptL, ← Finset.sum_coe_sort (t b)]; simp
    have hconv : ∀ b, ptL b (c0 b + cu b u) ∈ convexHull ℝ (t b : Set 𝔼) := fun b =>
      intrinsicInterior_subset (hopen b)
    have hhval : ∀ b, h (ptL b (c0 b + cu b u)) =
        fun i => (w₁ + (u : Fin (d + 1) → ℝ)) (Fin.castSucc i) := fun b => by
      rw [hAff b (hconv b)]
      have := (hlift b u).2
      rw [← liftw_init (w₁ + (u : Fin (d + 1) → ℝ)) (by
        rw [Pi.add_apply, hw₁last, show (u : Fin (d + 1) → ℝ) (Fin.last d) = 0 from
          LinearMap.mem_ker.1 u.2.2, add_zero])] at this
      exact (liftw_injective this).1
    refine ⟨fun i => ?_, fun i i' hii' => ?_, fun i i' => ?_⟩
    · rw [hF]
      exact ⟨htC (e i) (hconv (e i)), htA (e i) (hconv (e i))⟩
    · rw [hF, hF] at hii'
      have h1 := hopen (e i)
      rw [hii'] at h1
      have := SimplicialComplex.eq_of_mem_intrinsicInterior (ht (e i)) (ht (e i')) h1 (hopen (e i'))
      exact e.injective (htinj this)
    · rw [hF, hF, hhval, hhval]
  have hlow := finrank_le_of_dimLE F hFinj hO ⟨0, h0O⟩ himg (hgpA m' (kb ∘ e) h2)
  -- `dim W ≤ dim Q + 1`
  have hker : finrank ℝ ↥(LinearMap.ker (lastL d)) = d := by
    have h1 := LinearMap.finrank_range_add_finrank_ker (lastL d)
    have hsurj : LinearMap.range (lastL d) = ⊤ := by
      rw [LinearMap.range_eq_top]
      intro r; exact ⟨Pi.single (Fin.last d) r, by simp⟩
    rw [hsurj, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at h1
    omega
  have hWQ : finrank ℝ W ≤ finrank ℝ Q + 1 := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq W (LinearMap.ker (lastL d))
    have h2 := Submodule.finrank_le (W ⊔ LinearMap.ker (lastL d))
    rw [Module.finrank_fin_fun] at h2
    rw [← hQ] at h1
    omega
  have hsum_e : ∑ i, ((n ((kb ∘ e) i) : ℕ) : ℤ) = ∑ b, (n (kb b) : ℤ) :=
    Fintype.sum_equiv e _ _ fun i => rfl
  rw [hsum_e] at hlow
  have hWeq : (⨅ b, Submodule.span ℝ (y '' (t b : Set 𝔼))) = W := by
    simp only [hW, hSb]
  rw [hWeq]
  have hm2 : (2 : ℤ) ≤ m' := by exact_mod_cast h2
  nlinarith [hlow, hWQ]

end AdmissiblePrescribable.PLGen
