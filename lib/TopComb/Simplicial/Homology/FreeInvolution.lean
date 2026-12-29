module

public import TopComb.CohenMacaulay.Homology
public import TopComb.ConstructibleComplexes.Coefficients
public import TopComb.PosetFibers.HomologyFiber
public import TopComb.Simplicial.Homology.RedHomVanishing
public import TopComb.Simplicial.OrientedChains

/-!
# Homology modulo two of complexes with a free involution

Let `S` be a family of finite sets that is closed under subsets, and `τ` an involution of the
vertices that maps `S` to itself and maps no nonempty face to itself. A *tower* of height `j` on `x`
(`TopComb.SetChain.IsTower S τ j x`) is a sequence `x₀, …, x_j = x` of chains modulo two, with `xᵢ`
in degree `i`, such that `x₀` has augmentation `1` and `∂xᵢ₊₁ = xᵢ + τxᵢ`. The hemispheres of the
sphere `Sʲ` form such a tower, so its image under a `ℤ/2`-map `Sʲ → S` is a tower.

* `TopComb.SetChain.IsTower.ne_bd_add`: the top `x` of a tower is not of the form
  `∂b + (c + τc)`; in particular it is not zero.
* `TopComb.SetChain.IsTower.exists_succ`: if `H̃_j(S; ℤ/2) = 0`, a tower of height `j` extends to
  one of height `j + 1`.
* `TopComb.SetChain.IsTower.exists_nontrivial_redHom`: if the number of vertices of the faces of `S`
  is bounded and `S` has a tower of height `k`, then `H̃_d(S; ℤ/2) ≠ 0` for some `d ≥ k`.
* `TopComb.SetChain.nontrivial_redHom_int_or`: **the coefficient sequence** `ℤ → ℤ → ℤ/2`: if
  `H̃_d(S; ℤ/2) ≠ 0`, then `H̃_d(S; ℤ) ≠ 0` or `H̃_{d-1}(S; ℤ)` has an element of order two.

The third statement is the homological form of the theorem that a finite free `ℤ/2`-complex with a
`ℤ/2`-map from `Sᵏ` has nonzero reduced homology modulo two in some degree `d ≥ k`.

## References

* T. Matsushita, S. Wakatsuki, *Dominance complexes, neighborhood complexes and combinatorial
  Alexander duals*, J. Combin. Theory Ser. A 211 (2025), Lemma 4.4.
* P. E. Conner, E. E. Floyd, *Fixed point free involutions and equivariant maps*, Bull. Amer. Math.
  Soc. 66 (1960), 416–441.
-/

@[expose] public section

open Finset Finsupp

namespace TopComb.SetChain

section ZModTwo

variable {α β : Type*} [LinearOrder α] [LinearOrder β]

/-- Modulo two, the chain map of an injective vertex map sends a face to its image. -/
theorem chainMap_single_zmod_two {f : α → β} (hf : Function.Injective f) (s : Finset α)
    (r : ZMod 2) : chainMap (ZMod 2) f (single s r) = single (s.image f) r := by
  have hl : ((s.sort (· ≤ ·)).map f).toFinset = s.image f := by ext; simp
  rw [chainMap_single, oriented_eq_smul, hl]
  have h1 : oriented (ZMod 2) ((s.sort (· ≤ ·)).map f) (s.image f) = 1 := by
    have h := oriented_apply_toFinset_eq_or (ZMod 2) ((sort_nodup s (· ≤ ·)).map hf)
    rw [hl] at h
    exact h.elim id fun h => h.trans (by decide)
  rw [h1, one_smul, smul_single, smul_eq_mul, mul_one]

variable {τ : α → α}

theorem image_image_of_involutive (hτ : Function.Involutive τ) (s : Finset α) :
    (s.image τ).image τ = s := by
  rw [image_image, hτ.comp_self, image_id]

/-- The value of the image of a chain modulo two under an involution. -/
theorem chainMap_apply_of_involutive (hτ : Function.Involutive τ) (c : Finset α →₀ ZMod 2)
    (s : Finset α) : chainMap (ZMod 2) τ c s = c (s.image τ) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => rw [map_add, Finsupp.add_apply, hc, hd, Finsupp.add_apply]
  | single t r =>
    rw [chainMap_single_zmod_two hτ.injective, single_apply, single_apply]
    congr 1
    refine propext ⟨?_, ?_⟩
    · rintro rfl
      exact (image_image_of_involutive hτ t).symm
    · rintro rfl
      exact image_image_of_involutive hτ s

theorem chainMap_chainMap_of_involutive (hτ : Function.Involutive τ) (c : Finset α →₀ ZMod 2) :
    chainMap (ZMod 2) τ (chainMap (ZMod 2) τ c) = c := by
  rw [chainMap_comp, hτ.comp_self, chainMap_id]

omit [LinearOrder α] in
private theorem add_self_chain (c : Finset α →₀ ZMod 2) : c + c = 0 := by
  ext s
  rw [Finsupp.add_apply, Finsupp.zero_apply]
  exact CharTwo.add_self_eq_zero _

variable {S : Set (Finset α)}

/-- A chain modulo two that is invariant under a free involution is of the form `c + τc`. -/
theorem exists_add_chainMap_of_invariant (hτ : Function.Involutive τ)
    (hfree : ∀ s ∈ S, s.Nonempty → s.image τ ≠ s) {j : ℕ} {c : Finset α →₀ ZMod 2}
    (hc : supp (ZMod 2) S (j + 1) c) (h : c + chainMap (ZMod 2) τ c = 0) :
    ∃ b, supp (ZMod 2) S (j + 1) b ∧ c = b + chainMap (ZMod 2) τ b := by
  classical
  let o : LinearOrder (Finset α) := Classical.choice (exists_linearOrder _)
  rw [supp_iff] at hc
  refine ⟨c.filter fun s => o.lt s (s.image τ), ?_, ?_⟩
  · rw [supp_iff]
    intro s hs
    refine hc s fun h0 => hs ?_
    rw [Finsupp.filter_apply, h0, ite_self]
  · ext s
    have hs := DFunLike.congr_fun h s
    rw [Finsupp.add_apply, chainMap_apply_of_involutive hτ, Finsupp.zero_apply] at hs
    rw [Finsupp.add_apply, chainMap_apply_of_involutive hτ, Finsupp.filter_apply,
      Finsupp.filter_apply, image_image_of_involutive hτ, ← CharTwo.add_eq_zero.1 hs]
    rcases @lt_trichotomy _ o s (s.image τ) with h1 | h1 | h1
    · rw [ite_eq_left h1, ite_eq_right (@lt_asymm _ o.toPreorder _ _ h1), add_zero]
    · have h0 : c s = 0 := by
        by_contra h0
        obtain ⟨hsS, hcard⟩ := hc s h0
        exact hfree s hsS (card_pos.1 (by omega)) h1.symm
      rw [h0, ite_self, ite_self, add_zero]
    · rw [ite_eq_left h1, ite_eq_right (@lt_asymm _ o.toPreorder _ _ h1), zero_add]

/-- A tower of height `j` with top `x`: chains modulo two `x₀, …, x_j = x`, with `xᵢ` in degree `i`,
such that `x₀` has augmentation `1` and `∂xᵢ₊₁ = xᵢ + τxᵢ`. -/
def IsTower (S : Set (Finset α)) (τ : α → α) : ℕ → (Finset α →₀ ZMod 2) → Prop
  | 0, x => supp (ZMod 2) S 1 x ∧ bd (ZMod 2) x = single ∅ 1
  | j + 1, x => supp (ZMod 2) S (j + 2) x ∧
      ∃ y, IsTower S τ j y ∧ bd (ZMod 2) x = y + chainMap (ZMod 2) τ y

theorem IsTower.supp_top : ∀ {j : ℕ} {x : Finset α →₀ ZMod 2}, IsTower S τ j x →
    supp (ZMod 2) S (j + 1) x
  | 0, _, h => h.1
  | _ + 1, _, h => h.1

/-- The top of a tower is not the sum of a boundary and a chain `c + τc`. -/
theorem IsTower.ne_bd_add (hS : ∀ s ∈ S, ∀ t ⊆ s, t ∈ S) (hτ : Function.Involutive τ)
    (hSτ : ∀ s ∈ S, s.image τ ∈ S) (hfree : ∀ s ∈ S, s.Nonempty → s.image τ ≠ s) :
    ∀ {j : ℕ} {x : Finset α →₀ ZMod 2}, IsTower S τ j x → ∀ b c, supp (ZMod 2) S (j + 1) c →
      x ≠ bd (ZMod 2) b + (c + chainMap (ZMod 2) τ c)
  | 0, x, hx, b, c, hc => by
    rintro rfl
    have h := hx.2
    rw [map_add, bd_bd, zero_add, map_add, bd_chainMap _ hτ.injective] at h
    -- the augmentation of `c + τc` is twice that of `c`
    have h1 := DFunLike.congr_fun h ∅
    rw [Finsupp.add_apply, chainMap_apply_of_involutive hτ, image_empty,
      CharTwo.add_self_eq_zero, single_eq_same] at h1
    exact absurd h1 (by decide)
  | j + 1, x, ⟨_, y, hy, hxy⟩, b, c, hc => by
    rintro rfl
    rw [map_add, bd_bd, zero_add, map_add, bd_chainMap _ hτ.injective] at hxy
    have hbc : supp (ZMod 2) S (j + 1) (bd (ZMod 2) c) := supp_bd _ hS hc
    have h0 : (y + bd (ZMod 2) c) + chainMap (ZMod 2) τ (y + bd (ZMod 2) c) = 0 := by
      rw [map_add, add_add_add_comm, ← hxy, add_self_chain]
    obtain ⟨c', hc', he⟩ := exists_add_chainMap_of_invariant hτ hfree
      (Submodule.add_mem _ hy.supp_top hbc) h0
    refine IsTower.ne_bd_add hS hτ hSτ hfree hy c c' hc' ?_
    rw [← he, add_left_comm, add_self_chain, add_zero]

/-- If the reduced homology modulo two vanishes in degree `j`, a tower of height `j` extends. -/
theorem IsTower.exists_succ (hτ : Function.Involutive τ) (hSτ : ∀ s ∈ S, s.image τ ∈ S) {j : ℕ}
    {x : Finset α →₀ ZMod 2} (hx : IsTower S τ j x) (h : Acyc (ZMod 2) S (j + 1)) :
    ∃ x', IsTower S τ (j + 1) x' := by
  obtain ⟨x', h1, h2⟩ := h (x + chainMap (ZMod 2) τ x)
    (Submodule.add_mem _ hx.supp_top (supp_chainMap _ hτ.injective hSτ hx.supp_top)) (by
      rw [map_add, bd_chainMap _ hτ.injective]
      rcases j with _ | j
      · rw [hx.2, chainMap_single_zmod_two hτ.injective, image_empty, add_self_chain]
      · obtain ⟨_, y, -, hy⟩ := hx
        rw [hy, map_add, chainMap_chainMap_of_involutive hτ, add_comm (chainMap _ τ y),
          add_self_chain])
  exact ⟨x', h1, x, hx, h2⟩

/-- The image of a tower under an injective vertex map that commutes with the involutions. -/
theorem IsTower.map {T : Set (Finset β)} {σ : β → β} {f : α → β} (hf : Function.Injective f)
    (hST : ∀ s ∈ S, s.image f ∈ T) (hσ : σ ∘ f = f ∘ τ) :
    ∀ {j : ℕ} {x : Finset α →₀ ZMod 2}, IsTower S τ j x → IsTower T σ j (chainMap (ZMod 2) f x)
  | 0, x, hx => ⟨supp_chainMap _ hf hST hx.1, by
      rw [bd_chainMap _ hf, hx.2, chainMap_single_zmod_two hf, image_empty]⟩
  | j + 1, x, ⟨h1, y, hy, h2⟩ => ⟨supp_chainMap _ hf hST h1, chainMap (ZMod 2) f y,
      hy.map hf hST hσ, by
        rw [bd_chainMap _ hf, h2, map_add, chainMap_comp, chainMap_comp, hσ]⟩

/-- **Homology of free involutions.** Let `S` be a family of finite sets with a bounded number of
elements, closed under subsets, with an involution `τ` of the vertices that maps no nonempty face to
itself. If `S` has a tower of height `k`, then the reduced homology modulo two of `S` does not
vanish in some degree `d ≥ k`. -/
theorem IsTower.exists_nontrivial_redHom (hS : ∀ s ∈ S, ∀ t ⊆ s, t ∈ S)
    (hτ : Function.Involutive τ) (hSτ : ∀ s ∈ S, s.image τ ∈ S)
    (hfree : ∀ s ∈ S, s.Nonempty → s.image τ ≠ s) {N : ℕ} (hN : ∀ s ∈ S, s.card ≤ N) {k : ℕ}
    {x : Finset α →₀ ZMod 2} (hx : IsTower S τ k x) :
    ∃ d, k ≤ d ∧ Nontrivial (RedHom (ZMod 2) S d) := by
  by_contra! h
  have hex (i : ℕ) : ∃ x', IsTower S τ (k + i) x' := by
    induction i with
    | zero => exact ⟨x, hx⟩
    | succ i ih =>
      obtain ⟨y, hy⟩ := ih
      exact hy.exists_succ hτ hSτ (subsingleton_redHom_iff.1 (h (k + i) (by omega)))
  obtain ⟨y, hy⟩ := hex N
  have h0 : y = 0 := by
    ext s
    by_contra hs
    obtain ⟨h1, h2⟩ := (supp_iff _).1 hy.supp_top s hs
    have := hN s h1
    omega
  refine hy.ne_bd_add hS hτ hSτ hfree 0 0 (Submodule.zero_mem _) ?_
  rw [h0, map_zero, map_zero, add_zero, add_zero]

/-- The tower of height `k` of a family of faces with a vertex whose reduced homology modulo two
vanishes in the degrees below `k`. -/
theorem exists_isTower (hτ : Function.Involutive τ) (hSτ : ∀ s ∈ S, s.image τ ∈ S) {v : α}
    (hv : {v} ∈ S) : ∀ {k : ℕ}, (∀ j < k, Acyc (ZMod 2) S (j + 1)) → ∃ x, IsTower S τ k x
  | 0, _ => ⟨single {v} 1, Finsupp.single_mem_supported _ _ ⟨hv, card_singleton v⟩, by
      simp [bd_single, bdFace, sgn, pos]⟩
  | k + 1, h => by
      obtain ⟨x, hx⟩ := exists_isTower hτ hSτ hv (k := k) fun j hj => h j (by omega)
      exact hx.exists_succ hτ hSτ (h k (by omega))

end ZModTwo

section Integers

variable {α : Type*} [LinearOrder α] {S : Set (Finset α)}

/-- **The coefficient sequence of `ℤ → ℤ → ℤ/2`** in one degree: if the reduced homology of `S`
modulo two does not vanish in degree `d ≥ 1`, then `H̃_d(S; ℤ) ≠ 0` or `H̃_{d-1}(S; ℤ)` has an
element of order two. -/
theorem nontrivial_redHom_int_or (hS : ∀ s ∈ S, ∀ t ⊆ s, t ∈ S) {d : ℕ}
    (h : Nontrivial (RedHom (ZMod 2) S (d + 1))) :
    Nontrivial (RedHom ℤ S (d + 1)) ∨ ∃ x : RedHom ℤ S d, x ≠ 0 ∧ (2 : ℤ) • x = 0 := by
  by_contra! hcon
  obtain ⟨h1, h2⟩ := hcon
  rw [subsingleton_redHom_iff] at h1
  refine not_subsingleton_iff_nontrivial.2 h (subsingleton_redHom_iff.2 fun z hz hbz => ?_)
  let φ : ℤ →+* ZMod 2 := Int.castRingHom (ZMod 2)
  -- an integral lift of the cycle `z`
  let l : Finset α →₀ ℤ := z.mapRange (fun a => (a.val : ℤ)) (by simp)
  have hl : supp ℤ S (d + 2) l := Coefficients.supp_mapRange _ hz
  have hlz : mapCoeff φ l = z := by
    ext s
    rw [mapCoeff, mapRange_apply, mapRange_apply]
    change ((((z s).val : ℕ) : ℤ) : ZMod 2) = z s
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  have hbl : mapCoeff φ (bd ℤ l) = 0 := by rw [mapCoeff_bd, hlz, hbz]
  -- half of the boundary of the lift
  let y : Finset α →₀ ℤ := (bd ℤ l).mapRange (fun a => a / 2) (by simp)
  have hy2 : (2 : ℤ) • y = bd ℤ l := by
    ext s
    have h0 : (((bd ℤ l) s : ℤ) : ZMod 2) = 0 := DFunLike.congr_fun hbl s
    have h0' : (2 : ℤ) ∣ (bd ℤ l) s := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 h0
    rw [Finsupp.smul_apply, mapRange_apply, smul_eq_mul, Int.mul_ediv_cancel' h0']
  have hy : supp ℤ S (d + 1) y := Coefficients.supp_mapRange _ (supp_bd ℤ hS hl)
  have hby : bd ℤ y = 0 := by
    have h0 : (2 : ℤ) • bd ℤ y = 0 := by rw [← map_smul, hy2, bd_bd]
    exact (smul_eq_zero.1 h0).resolve_left two_ne_zero
  have hx := h2 (homClass ℤ S d ⟨y, hy, hby⟩)
  obtain ⟨w, hw, hwy⟩ : y ∈ boundaries ℤ S d := by
    by_contra hyb
    refine hx (fun h0 => hyb (homClass_eq_zero_iff.1 h0)) ?_
    rw [← map_smul]
    exact homClass_eq_zero_iff.2 ⟨l, hl, hy2.symm⟩
  obtain ⟨b, hb, hbb⟩ := h1 (l - (2 : ℤ) • w)
    (Submodule.sub_mem _ hl (Submodule.smul_mem _ _ hw)) (by
      rw [map_sub, map_smul, hwy, hy2, sub_self])
  refine ⟨mapCoeff φ b, Coefficients.supp_mapRange _ hb, ?_⟩
  rw [← mapCoeff_bd, hbb, mapCoeff_sub, mapCoeff_smul, hlz]
  have h0 : φ 2 = 0 := by decide
  rw [h0, zero_smul, sub_zero]

end Integers

end TopComb.SetChain
