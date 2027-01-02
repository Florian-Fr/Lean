module

public import Mathlib.LinearAlgebra.FreeModule.PID
public import TopComb.CohenMacaulay.Homology
public import TopComb.ConstructibleComplexes.Coefficients
public import TopComb.Leray.CollapsibilityNumber
public import TopComb.Simplicial.OrientedChains

@[expose] public section

/-!
# The integral homology of collapsible complexes in the top degree

Let `S` be a `d`-collapsible complex. Its integral reduced homology vanishes in the degrees `i ≥ d`,
and `H̃_{d-1}(S; ℤ)` is a free abelian group of finite rank.

* `TopComb.Leray.mem_boundaries_of_smul_mem`: if `H̃_{d+1}(S; ℤ/N) = 0`, then `H̃_d(S; ℤ)` has no
  `N`-torsion.
* `TopComb.Leray.IsCollapsible.free_redHom`: the group `H̃_d(S; ℤ)` of a `(d + 1)`-collapsible
  complex is free of finite rank.
* `TopComb.Leray.exists_leftInverse_redHom_induced`: if the links of the vertices of a finite
  complex `S` are `m`-collapsible, `m ≥ 1`, then for sets `W ⊆ W'` of vertices the map
  `H̃_m(S[W]; ℤ) → H̃_m(S[W']; ℤ)` has a left inverse, and its cokernel is free.

## References

* S. Selvaraja, *Collapsibility of Vietoris–Rips complexes of hypercube graphs in codimension two*,
  arXiv:2611.20820, Section 6.1.
-/

open Finset Finsupp TopComb.SetChain

namespace TopComb.Leray

variable {α : Type*} [LinearOrder α] {S : Set (Finset α)}

/-! ### Torsion -/

/-- An abelian group is torsion-free if `N x = 0` implies `x = 0` for the natural numbers `N ≠ 0`.
-/
theorem isTorsionFree_int_of_nat {M : Type*} [AddCommGroup M]
    (h : ∀ N : ℕ, N ≠ 0 → ∀ x : M, (N : ℤ) • x = 0 → x = 0) : Module.IsTorsionFree ℤ M where
  isSMulRegular r hr := by
    intro x y hxy
    have hr0 : r.natAbs ≠ 0 := Int.natAbs_ne_zero.2 hr.ne_zero
    have h1 : r • (x - y) = 0 := by
      rw [smul_sub, sub_eq_zero]
      exact hxy
    refine sub_eq_zero.1 (h _ hr0 _ ?_)
    rcases Int.natAbs_eq r with h2 | h2
    · rwa [← h2]
    · rw [← neg_neg (r.natAbs : ℤ), ← h2, neg_smul, h1, neg_zero]

/-- If `H̃_{d+1}(S; ℤ/N) = 0` and `N ≠ 0`, then a chain `x` such that `N x` is a boundary is a
boundary: `H̃_d(S; ℤ)` has no `N`-torsion. -/
theorem mem_boundaries_of_smul_mem (hS : IsLowerSet S) {d N : ℕ} (hN : N ≠ 0)
    (h : HZero (ZMod N) S (d + 1)) {x : Finset α →₀ ℤ}
    (hx : (N : ℤ) • x ∈ boundaries ℤ S d) : x ∈ boundaries ℤ S d := by
  have : NeZero N := ⟨hN⟩
  have hN' : (N : ℤ) ≠ 0 := by exact_mod_cast hN
  let φ : ℤ →+* ZMod N := Int.castRingHom (ZMod N)
  obtain ⟨w, hw, hwx⟩ := hx
  -- the chain `w` is a cycle modulo `N`, so it is a boundary modulo `N`
  have h1 : bd (ZMod N) (mapCoeff φ w) = 0 := by
    rw [← mapCoeff_bd, hwx, mapCoeff_smul]
    simp [φ]
  obtain ⟨u, hu, huw⟩ := h (mapCoeff φ w) (Coefficients.supp_mapRange _ hw) h1
  let l : Finset α →₀ ℤ := u.mapRange (fun a => (a.val : ℤ)) (by simp)
  have hl : supp ℤ S (d + 3) l := Coefficients.supp_mapRange _ hu
  have hlu : mapCoeff φ l = u := by
    ext s
    rw [mapCoeff, mapRange_apply, mapRange_apply]
    change ((((u s).val : ℕ) : ℤ) : ZMod N) = u s
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  let y : Finset α →₀ ℤ := (w - bd ℤ l).mapRange (fun a => a / N) (by simp)
  have hy : (N : ℤ) • y = w - bd ℤ l := by
    ext s
    have h0 : mapCoeff φ (w - bd ℤ l) s = 0 := by
      rw [mapCoeff_sub, mapCoeff_bd, hlu, huw, sub_self, Finsupp.coe_zero, Pi.zero_apply]
    have h0' : (N : ℤ) ∣ (w - bd ℤ l) s := (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).1 h0
    rw [Finsupp.smul_apply, mapRange_apply, smul_eq_mul, Int.mul_ediv_cancel' h0']
  have h2 : bd ℤ y = x := by
    refine smul_right_injective _ hN' ?_
    change (N : ℤ) • bd ℤ y = (N : ℤ) • x
    rw [← map_smul, hy, map_sub, bd_bd, sub_zero, hwx]
  exact ⟨y, Coefficients.supp_mapRange _
    (supp_sub ℤ hw (supp_bd ℤ (isLowerSet_iff_forall_subset.1 hS) hl)), h2⟩

theorem finite_redHom (hfin : S.Finite) (d : ℕ) : Module.Finite ℤ (RedHom ℤ S d) := by
  have hf : Finite (faces S (d + 1)) := hfin.subset fun _ h => h.1
  have : Module.Finite ℤ (supported ℤ ℤ (faces S (d + 1))) :=
    .equiv (supportedEquivFinsupp (M := ℤ) (R := ℤ) (faces S (d + 1))).symm
  have : Module.Finite ℤ (cycles ℤ S d) := .of_injective
    (Submodule.inclusion (inf_le_left : cycles ℤ S d ≤ supported ℤ ℤ (faces S (d + 1))))
    (Submodule.inclusion_injective _)
  exact .of_surjective _ (homClass_surjective d)

/-- If the homology of the finite complex `S` in degree `d + 1` vanishes for the coefficients `ℤ/N`,
for all `N ≠ 0`, then `H̃_d(S; ℤ)` is free of finite rank. -/
theorem free_redHom (hS : IsLowerSet S) (hfin : S.Finite) {d : ℕ}
    (h : ∀ N : ℕ, N ≠ 0 → HZero (ZMod N) S (d + 1)) : Module.Free ℤ (RedHom ℤ S d) := by
  have := finite_redHom hfin d
  have : Module.IsTorsionFree ℤ (RedHom ℤ S d) := isTorsionFree_int_of_nat fun N hN x hx => by
    obtain ⟨z, rfl⟩ := homClass_surjective d x
    rw [← map_smul, homClass_eq_zero_iff] at hx
    exact homClass_eq_zero_iff.2 (mem_boundaries_of_smul_mem hS hN (h N hN) hx)
  infer_instance

/-- **The top homology of a collapsible complex.** If `S` is `(d + 1)`-collapsible, then
`H̃_i(S; ℤ) = 0` for `i > d`, and `H̃_d(S; ℤ)` is free of finite rank. -/
theorem IsCollapsible.free_redHom (hS : IsLowerSet S) {d : ℕ} (h : IsCollapsible (d + 1) S) :
    (∀ i, d < i → HZero ℤ S i) ∧ Module.Finite ℤ (RedHom ℤ S d) ∧
      Module.Free ℤ (RedHom ℤ S d) :=
  ⟨fun _ hi => (h.isLeray hS).hZero hi, finite_redHom h.finite d,
    Leray.free_redHom hS h.finite fun _ _ => (h.isLeray hS).hZero le_rfl⟩

/-! ### Adding a vertex -/

/-- The inclusion of the complex `A` in the complex `B ⊇ A` is injective on the integral homology of
the cycles with `n` vertices, and its cokernel has no torsion. -/
structure PureIn (A B : Set (Finset α)) (n : ℕ) : Prop where
  /-- Injectivity. -/
  boundsIn : BoundsIn ℤ A B n
  /-- If `N z` is homologous in `B` to a cycle of `A`, then so is `z`. -/
  exists_cycle : ∀ N : ℕ, N ≠ 0 → ∀ z a, supp ℤ B n z → bd ℤ z = 0 → supp ℤ A n a → bd ℤ a = 0 →
    (∃ y, supp ℤ B (n + 1) y ∧ bd ℤ y = (N : ℤ) • z - a) →
      ∃ a', supp ℤ A n a' ∧ bd ℤ a' = 0 ∧ ∃ y, supp ℤ B (n + 1) y ∧ bd ℤ y = z - a'

theorem PureIn.refl (A : Set (Finset α)) (n : ℕ) : PureIn A A n :=
  ⟨fun _ _ _ h => h, fun _ _ z _ hz hbz _ _ _ => ⟨z, hz, hbz, 0, supp_zero ℤ _ _, by simp⟩⟩

theorem PureIn.trans {A B C : Set (Finset α)} {n : ℕ} (h : PureIn A B n) (h' : PureIn B C n)
    (hAB : A ⊆ B) (hBC : B ⊆ C) : PureIn A C n := by
  refine ⟨h.boundsIn.trans h'.boundsIn hAB, fun N hN z a hz hbz ha hba hy => ?_⟩
  obtain ⟨y, hy, hyz⟩ := hy
  obtain ⟨b, hb, hbb, w, hw, hwz⟩ := h'.exists_cycle N hN z a hz hbz (supp_mono ℤ hAB ha) hba
    ⟨y, hy, hyz⟩
  have h1 : ∃ y, supp ℤ B (n + 1) y ∧ bd ℤ y = (N : ℤ) • b - a := by
    refine h'.boundsIn _ (supp_sub ℤ (Submodule.smul_mem _ _ hb) (supp_mono ℤ hAB ha))
      (by rw [map_sub, map_smul, hbb, hba, smul_zero, sub_zero])
      ⟨y - (N : ℤ) • w, supp_sub ℤ hy (Submodule.smul_mem _ _ hw), ?_⟩
    rw [map_sub, map_smul, hyz, hwz, smul_sub]
    abel
  obtain ⟨a', ha', hba', y', hy', hyb⟩ := h.exists_cycle N hN b a hb hbb ha hba h1
  refine ⟨a', ha', hba', w + y', supp_add ℤ hw (supp_mono ℤ hBC hy'), ?_⟩
  rw [map_add, hwz, hyb]
  abel

/-- Adding a vertex `v` whose link has no integral homology in degree `m`, and no torsion in degree
`m - 1`: the homology of the deletion of `v` in degree `m` is a pure subgroup of that of `S`. -/
theorem pureIn_vertexDeletion (hS : IsLowerSet S) {v : α} {m : ℕ}
    (h0 : Acyc ℤ (vertexLink S v) (m + 2))
    (h1 : ∀ N : ℕ, N ≠ 0 → ∀ x, (N : ℤ) • x ∈ boundaries ℤ (vertexLink S v) m →
      x ∈ boundaries ℤ (vertexLink S v) m) : PureIn (vertexDeletion S v) S (m + 2) := by
  have hΛ := vertexLink_subset_vertexDeletion (v := v) hS
  refine ⟨?_, fun N hN z a hz hbz ha hba ⟨w, hw, hwz⟩ => ?_⟩
  · rintro a ha hba ⟨w, hw, hwa⟩
    obtain ⟨w₀, w₁, rfl, h₀, h₁⟩ := exists_add_cone_of_supp ℤ hw v
    have a₀ := avoids_of_supp_vertexDeletion ℤ h₀
    have a₁ := avoids_of_supp_vertexLink ℤ h₁
    rw [bd_add_cone, ← sub_eq_zero, add_sub_right_comm] at hwa
    obtain ⟨h2, h3⟩ := eq_zero_of_add_cone_eq_zero ℤ (Avoids.sub ℤ
      (Avoids.add ℤ (avoids_bd ℤ a₀) a₁) (avoids_of_supp_vertexDeletion ℤ ha))
      (Avoids.neg ℤ (avoids_bd ℤ a₁)) hwa
    obtain ⟨u, hu, huw⟩ := h0 w₁ h₁ (neg_eq_zero.1 h3)
    exact ⟨w₀ + u, supp_add ℤ h₀ (supp_mono ℤ hΛ hu), by
      rw [map_add, huw]; exact sub_eq_zero.1 h2⟩
  · obtain ⟨z₀, z₁, rfl, h₀, h₁⟩ := exists_add_cone_of_supp ℤ hz v
    obtain ⟨w₀, w₁, rfl, k₀, k₁⟩ := exists_add_cone_of_supp ℤ hw v
    have a₀ := avoids_of_supp_vertexDeletion ℤ h₀
    have a₁ := avoids_of_supp_vertexLink ℤ h₁
    have b₀ := avoids_of_supp_vertexDeletion ℤ k₀
    have b₁ := avoids_of_supp_vertexLink ℤ k₁
    rw [bd_add_cone] at hbz hwz
    obtain ⟨h2, h3⟩ := eq_zero_of_add_cone_eq_zero ℤ (Avoids.add ℤ (avoids_bd ℤ a₀) a₁)
      (Avoids.neg ℤ (avoids_bd ℤ a₁)) hbz
    have h4 : (bd ℤ w₀ + w₁ - (N : ℤ) • z₀ + a) + cone ℤ v (-bd ℤ w₁ - (N : ℤ) • z₁) = 0 := by
      rw [smul_add, ← map_smul] at hwz
      rw [map_sub, ← sub_eq_zero.2 hwz]
      abel
    have s₀ : Avoids ℤ v ((N : ℤ) • z₀) := fun t ht => a₀ t fun h => ht (by simp [h])
    have s₁ : Avoids ℤ v ((N : ℤ) • z₁) := fun t ht => a₁ t fun h => ht (by simp [h])
    have h5 := (eq_zero_of_add_cone_eq_zero ℤ (Avoids.add ℤ
      (Avoids.sub ℤ (Avoids.add ℤ (avoids_bd ℤ b₀) b₁) s₀) (avoids_of_supp_vertexDeletion ℤ ha))
      (Avoids.sub ℤ (Avoids.neg ℤ (avoids_bd ℤ b₁)) s₁) h4).2
    obtain ⟨u, hu, huz⟩ := h1 N hN z₁ ⟨-w₁, supp_neg ℤ k₁, by rw [map_neg, sub_eq_zero.1 h5]⟩
    refine ⟨z₀ + u, supp_add ℤ h₀ (supp_mono ℤ hΛ hu), by rw [map_add, huz, h2],
      -cone ℤ v u, supp_neg ℤ (supp_cone_of_vertexLink ℤ hu), ?_⟩
    rw [map_neg, bd_cone_eq, huz]
    abel

/-- If the links of the vertices of `S` are `(m + 1)`-collapsible, then for `W ⊆ W'` the integral
homology of `S[W]` in degree `m + 1` is a pure subgroup of that of `S[W']`. -/
theorem pureIn_induced (hS : IsLowerSet S) {m : ℕ}
    (h : ∀ v, {v} ∈ S → IsCollapsible (m + 1) (link S {v})) {W W' : Finset α} (hW : W ⊆ W') :
    PureIn (induced S W) (induced S W') (m + 2) := by
  induction hn : #(W' \ W) generalizing W with
  | zero =>
    obtain rfl : W = W' := hW.antisymm (sdiff_eq_empty_iff_subset.1 (card_eq_zero.1 hn))
    exact .refl _ _
  | succ k ih =>
    obtain ⟨v, hv⟩ : (W' \ W).Nonempty := card_pos.1 (by omega)
    rw [mem_sdiff] at hv
    have h1 : insert v W ⊆ W' := insert_subset hv.1 hW
    have h2 := ih h1 (by
      rw [sdiff_insert, card_erase_of_mem (mem_sdiff.2 hv)]
      omega)
    have hS1 := isLowerSet_induced hS (insert v W)
    have h3 : vertexDeletion (induced S (insert v W)) v = induced S W := by
      ext s
      simp only [vertexDeletion, mem_induced, Set.mem_ofPred_eq]
      constructor
      · exact fun h => ⟨h.1.1, (subset_insert_iff_of_notMem h.2).1 h.1.2⟩
      · exact fun h => ⟨⟨h.1, h.2.trans (subset_insert _ _)⟩, fun h' => hv.2 (h.2 h')⟩
    refine PureIn.trans ?_ h2 (fun s hs => ⟨hs.1, hs.2.trans (subset_insert _ _)⟩)
      fun s hs => ⟨hs.1, hs.2.trans h1⟩
    rw [← h3]
    by_cases hvS : {v} ∈ S
    · have hlow := isLowerSet_link hS {v}
      have h4 : vertexLink (induced S (insert v W)) v = induced (link S {v}) (insert v W) := by
        rw [vertexLink_eq_link, link_induced (singleton_subset_iff.2 (mem_insert_self v W))]
      have h5 := (h v hvS).induced hlow (insert v W)
      have h6 := isLowerSet_induced hlow (insert v W)
      refine pureIn_vertexDeletion hS1 ?_ ?_
      · rw [h4]
        exact (h5.isLeray h6).hZero (R := ℤ) le_rfl
      · rw [h4]
        exact fun N hN x hx => mem_boundaries_of_smul_mem h6 hN ((h5.isLeray h6).hZero le_rfl) hx
    · have h4 : vertexLink (induced S (insert v W)) v = ∅ := by
        refine Set.eq_empty_of_forall_notMem fun s hs => hvS (hS ?_ hs.2.1)
        exact singleton_subset_iff.2 (mem_insert_self v s)
      refine pureIn_vertexDeletion hS1 ?_ ?_
      · rw [h4]
        exact acyc_of_card_ne fun s hs => hs.elim
      · rw [h4]
        exact fun N hN x hx => mem_boundaries_of_smul_mem isLowerSet_empty hN
          (acyc_of_card_ne fun s hs => hs.elim) hx

theorem chainMap_id (c : Finset α →₀ ℤ) : chainMap ℤ id c = c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => rw [map_add, hc, hd]
  | single s a =>
    rw [chainMap_single, List.map_id, oriented_sort, smul_single, smul_eq_mul, mul_one]

/-- The map on integral reduced homology that is induced by an inclusion `A ⊆ B` of complexes. -/
noncomputable def inclusionRedHom {A B : Set (Finset α)} (hAB : A ⊆ B) (d : ℕ) :
    RedHom ℤ A d →ₗ[ℤ] RedHom ℤ B d :=
  RedHom.map Function.injective_id (fun s hs => by rw [image_id]; exact hAB hs) d

theorem inclusionRedHom_homClass {A B : Set (Finset α)} (hAB : A ⊆ B) {d : ℕ}
    (z : cycles ℤ A d) : inclusionRedHom hAB d (homClass ℤ A d z) =
      homClass ℤ B d ⟨z, supp_mono ℤ hAB z.2.1, z.2.2⟩ := by
  rw [inclusionRedHom, RedHom.map_homClass]
  congr 2
  exact chainMap_id _

/-- **Split injectivity in the top degree** (Theorem 6.3 (a) of arXiv:2611.20820). Let the links of
the vertices of the finite complex `S` be `(m + 1)`-collapsible. For `W ⊆ W'` the map
`H̃_{m+1}(S[W]; ℤ) → H̃_{m+1}(S[W']; ℤ)` has a left inverse, and its cokernel is free of finite
rank. -/
theorem exists_leftInverse_redHom_induced (hS : IsLowerSet S) {m : ℕ}
    (h : ∀ v, {v} ∈ S → IsCollapsible (m + 1) (link S {v})) {W W' : Finset α}
    (hW : induced S W ⊆ induced S W') (hW' : W ⊆ W') :
    (∃ p : RedHom ℤ (induced S W') (m + 1) →ₗ[ℤ] RedHom ℤ (induced S W) (m + 1),
      p ∘ₗ inclusionRedHom hW (m + 1) = LinearMap.id) ∧
      Module.Finite ℤ (RedHom ℤ (induced S W') (m + 1) ⧸
        LinearMap.range (inclusionRedHom hW (m + 1))) ∧
      Module.Free ℤ (RedHom ℤ (induced S W') (m + 1) ⧸
        LinearMap.range (inclusionRedHom hW (m + 1))) := by
  have hpure := pureIn_induced hS h hW'
  have hinj : Function.Injective (inclusionRedHom hW (m + 1)) := by
    refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
    obtain ⟨z, rfl⟩ := homClass_surjective _ x
    rw [inclusionRedHom_homClass, homClass_eq_zero_iff] at hx
    exact homClass_eq_zero_iff.2 (hpure.boundsIn _ z.2.1 z.2.2 hx)
  have hfin := finite_redHom (finite_induced S W') (m + 1)
  have hfinQ : Module.Finite ℤ (RedHom ℤ (induced S W') (m + 1) ⧸
      LinearMap.range (inclusionRedHom hW (m + 1))) := inferInstance
  have htf : Module.IsTorsionFree ℤ (RedHom ℤ (induced S W') (m + 1) ⧸
      LinearMap.range (inclusionRedHom hW (m + 1))) := isTorsionFree_int_of_nat fun N hN x hx => by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨z, rfl⟩ := homClass_surjective _ x
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, LinearMap.mem_range] at hx
    obtain ⟨y, hy⟩ := hx
    obtain ⟨a, rfl⟩ := homClass_surjective _ y
    rw [inclusionRedHom_homClass, ← map_smul, eq_comm, homClass_eq_iff] at hy
    obtain ⟨a', ha', hba', hy'⟩ := hpure.exists_cycle N hN z a z.2.1 z.2.2 a.2.1 a.2.2 hy
    rw [Submodule.Quotient.mk_eq_zero, LinearMap.mem_range]
    refine ⟨homClass ℤ _ _ ⟨a', ha', hba'⟩, ?_⟩
    rw [inclusionRedHom_homClass, eq_comm, homClass_eq_iff]
    exact hy'
  have hfree : Module.Free ℤ (RedHom ℤ (induced S W') (m + 1) ⧸
      LinearMap.range (inclusionRedHom hW (m + 1))) := inferInstance
  refine ⟨?_, hfinQ, hfree⟩
  obtain ⟨s, hs⟩ := Module.projective_lifting_property
    (LinearMap.range (inclusionRedHom hW (m + 1))).mkQ LinearMap.id (Submodule.mkQ_surjective _)
  let e := LinearEquiv.ofInjective _ hinj
  have hmem : ∀ x, (LinearMap.id - s ∘ₗ (LinearMap.range (inclusionRedHom hW (m + 1))).mkQ :
      RedHom ℤ (induced S W') (m + 1) →ₗ[ℤ] _) x ∈
        LinearMap.range (inclusionRedHom hW (m + 1)) := fun x => by
    rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, LinearMap.sub_apply, map_sub,
      sub_eq_zero]
    exact (LinearMap.congr_fun hs _).symm
  refine ⟨e.symm.toLinearMap ∘ₗ LinearMap.codRestrict _ _ hmem, LinearMap.ext fun x => ?_⟩
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_eq,
    LinearMap.id_apply]
  refine Subtype.ext ?_
  rw [LinearMap.codRestrict_apply, LinearMap.sub_apply, LinearMap.comp_apply, Submodule.mkQ_apply,
    (Submodule.Quotient.mk_eq_zero _).2 (LinearMap.mem_range_self _ x), map_zero, sub_zero]
  rfl

end TopComb.Leray
