module

public import TopComb.BoxCriterion.AssociatedSpaces
public import TopComb.Cech.MappingCylinderSequence
public import TopComb.Cech.RelativeFibres

/-!
# Equivariant maps with acyclic fibres outside some strata

Let a finite group `G` act freely on the compact Hausdorff space `E`, and on the compact Hausdorff
spaces `S`, `T` and `C`, where `C` is contractible. Let `φ : T → S` and `ψ : T → C` be
equivariant maps that separate the points of `T`. Then `T` is a closed subspace of `S × C`, and the
fibre of `φ` over `y` is a closed subspace `F_y` of `C`.

The theorem of Vietoris and Begle says that `E ×_G T → E ×_G S` is injective in Čech cohomology in
the degree `n` if the fibres have the cohomology of a point in the degrees `< n`. Here the condition
in the degree `n - 1` is omitted for some points `y`: it suffices that there is a path `γ` from `y`
to a point of lower rank with `F_y ⊆ F_{γ(t)}` for all `t`.

* `TopComb.BoxCriterion.injective_borelPullback_of_paths`: the statement.

**Proof.** Consider `Z = E ×_G (S × C)`, its closed subspace `K = E ×_G T`, and the projection of
`Z` to `E ×_G S`, whose fibres are contractible. A class of the base that vanishes on `K` gives a
class `z` in `Ȟⁿ(Z, K)`. The relative groups of the fibres are the groups `Ȟᵏ(C, F_y)`. They vanish
for `k < n`, so `z = 0` if `z` vanishes on the fibres. If the condition holds at `y`, this is clear.
Otherwise the path gives a homotopy of maps of pairs, and `z` vanishes on the fibre at `y` if it
does so at the end of the path. The statement follows by induction on the rank. The corresponding
step in arXiv:2611.41670 is the vanishing of the global sections of a Leray sheaf (Theorem 2.3).
-/

@[expose] public section

noncomputable section

open Set CategoryTheory Topology MulAction TopComb.Cech unitInterval
open TopComb.BorelCech hiding cohomology

namespace TopComb.BoxCriterion

variable {G : Type} [Group G] {E S T C : Type} [TopologicalSpace E] [MulAction G E]
  [TopologicalSpace S] [MulAction G S] [TopologicalSpace T] [MulAction G T]
  [TopologicalSpace C] [MulAction G C] {R : Type} [CommRing R] {M : ModuleCat.{0} R} {n : ℕ}

/-- The fibre of `φ : T → S` over `y` as a subset of `C`, for a map `ψ : T → C`. -/
def fibreIn (φ : C(T, S)) (ψ : C(T, C)) (y : S) : Set C := ψ '' (φ ⁻¹' {y})

section Pair

variable [T2Space C] [CompactSpace C] [ContractibleSpace C] [CompactSpace T] [T2Space S]

omit [MulAction G S] [MulAction G T] [MulAction G C] in
/-- If the fibre of `φ` over `y` has the cohomology of a point in the degrees below `n`, the groups
`Ȟᵏ(C, F_y; M)` vanish for `k ≤ n`. -/
theorem subsingleton_cohomology_fibreIn (φ : C(T, S)) (ψ : C(T, C))
    (hinj : ∀ t t', φ t = φ t' → ψ t = ψ t' → t = t') (y : S) (hn : 0 < n)
    (h : ∀ k < n, IsIso (pointCohomologyMap ↥(φ ⁻¹' {y}) M k)) {k : ℕ} (hk : k ≤ n) :
    Subsingleton (cohomology PUnit.{1} C (fibreIn φ ψ y) M k) := by
  let e : ↥(φ ⁻¹' {y}) → C := fun t => ψ t
  have : CompactSpace ↥(φ ⁻¹' {y}) :=
    isCompact_iff_compactSpace.1 (isClosed_singleton.preimage φ.continuous).isCompact
  have he : IsClosedEmbedding e := (ψ.continuous.comp continuous_subtype_val).isClosedEmbedding
    fun t t' ht => Subtype.ext (hinj _ _ ((show φ t = y from t.2).trans t'.2.symm) ht)
  have hr : range e = fibreIn φ ψ y := (image_eq_range _ _).symm
  obtain ⟨c, ⟨H⟩⟩ := id_nullhomotopic C
  have h1 := (subsingleton_cohomology_iff_of_retraction M he
    (⟨fun _ => c, continuous_const⟩ : C(PUnit.{1}, C)) ⟨fun _ => PUnit.unit, continuous_const⟩
    (fun _ => rfl) H.symm (⟨fun _ => PUnit.unit, continuous_const⟩ : C(↥(φ ⁻¹' {y}), PUnit.{1}))
    (fun _ => rfl) n).2 ⟨h, ?_⟩ k hk
  · rwa [hr] at h1
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have := subsingleton_cohomology_singleton_succ (X := PUnit.{1}) (A := ∅) rfl PUnit.unit M m
    have h2 := (Cech.bijective_cohomologyMap_homeomorph M (m + 1)
      (Homeomorph.homeomorphOfUnique ↥({PUnit.unit} : Set PUnit.{1}) PUnit.{1})
      (A := Subtype.val ⁻¹' ∅) (B := ∅) rfl).1.subsingleton
    rw [ModuleCat.mono_iff_injective]
    exact Function.injective_of_subsingleton _

end Pair

variable [Finite G] [CompactSpace E] [T2Space E] [ContinuousConstSMul G E] [CompactSpace S]
  [T2Space S] [CompactSpace T] [T2Space T] [ContinuousConstSMul G T] [CompactSpace C] [T2Space C]
  [ContractibleSpace C] [ContinuousConstSMul G C] [ContinuousConstSMul G S]
  (hfree : ∀ (g : G) (e : E), g • e = e → g = 1)
  (φ : C(T, S)) (hφ : ∀ (g : G) (t : T), φ (g • t) = g • φ t)
  (ψ : C(T, C)) (hψ : ∀ (g : G) (t : T), ψ (g • t) = g • ψ t)

include hfree hψ in
/-- **Vietoris–Begle with exceptional strata.** Let a finite group `G` act freely on the compact
Hausdorff space `E`, and on the compact Hausdorff spaces `S`, `T` and `C`, where `C` is
contractible, and let `φ : T → S` and `ψ : T → C` be equivariant maps that separate the points of
`T`. Suppose that the fibres of `φ` have the cohomology of a point in the degrees below `n`,
`n ≥ 1`, and that for every `y` the fibre over `y` has the cohomology of a point in the degree `n`,
or there is a path `γ` from `y` to a point of lower rank such that the fibre over `y` is contained
in the fibre over `γ(t)` for all `t`, as subsets of `C`. Then `Ȟⁿ⁺¹(E ×_G S; M) → Ȟⁿ⁺¹(E ×_G T; M)`
is injective. -/
theorem injective_borelPullback_of_paths (hn : 0 < n)
    (hinj : ∀ t t', φ t = φ t' → ψ t = ψ t' → t = t')
    (hfib : ∀ y, ∀ k < n, IsIso (pointCohomologyMap ↥(φ ⁻¹' {y}) M k)) (rank : S → ℕ)
    (hpath : ∀ y, IsIso (pointCohomologyMap ↥(φ ⁻¹' {y}) M n) ∨ ∃ (y' : S) (γ : Path y y'),
      rank y' < rank y ∧ ∀ t, fibreIn φ ψ y ⊆ fibreIn φ ψ (γ t)) :
    Function.Injective (borelPullback (E := E) M φ hφ (n + 1)) := by
  let χ : C(T, S × C) := φ.prodMk ψ
  have hχ (g : G) (t : T) : χ (g • t) = g • χ t := Prod.ext (hφ g t) (hψ g t)
  let q : C(S × C, S) := ⟨Prod.fst, continuous_fst⟩
  have hq (g : G) (x : S × C) : q (g • x) = g • q x := rfl
  have : T2Space (AssocSpace G E T) := t2Space_orbitRel_quotient_of_finite
  have : T2Space (AssocSpace G E S) := t2Space_orbitRel_quotient_of_finite
  have : T2Space (AssocSpace G E (S × C)) := t2Space_orbitRel_quotient_of_finite
  let r := borelMap E q hq
  let j := borelMap E χ hχ
  let K : Set (AssocSpace G E (S × C)) := range j
  have hK : IsClosed K := (isCompact_range j.continuous).isClosed
  have hj : IsClosedEmbedding j := j.continuous.isClosedEmbedding fun a b hab => by
    induction a using Quotient.inductionOn with | h a
    induction b using Quotient.inductionOn with | h b
    obtain ⟨g, hg⟩ := Quotient.exact hab
    have h1 : g • b.1 = a.1 := congrArg Prod.fst hg
    refine Quotient.sound ⟨g, Prod.ext h1 ?_⟩
    have h2 : g • χ b.2 = χ a.2 := congrArg Prod.snd hg
    rw [← hχ] at h2
    exact hinj _ _ (congrArg Prod.fst h2) (congrArg Prod.snd h2)
  -- the fibres of the projection
  let i (e : E) (y : S) : C(C, AssocSpace G E (S × C)) :=
    ⟨fun c => Quotient.mk _ (e, (y, c)), continuous_quotient_mk'.comp (by fun_prop)⟩
  have hiK (e : E) (y : S) : i e y ⁻¹' K = fibreIn φ ψ y := by
    ext c
    constructor
    · rintro ⟨a, ha⟩
      induction a using Quotient.inductionOn with | h a
      obtain ⟨g, hg⟩ := Quotient.exact ha
      have h2 : g • (y, c) = χ a.2 := congrArg Prod.snd hg
      have h3 : χ (g⁻¹ • a.2) = (y, c) := by rw [hχ, ← h2, inv_smul_smul]
      exact ⟨g⁻¹ • a.2, congrArg Prod.fst h3, congrArg Prod.snd h3⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨Quotient.mk _ (e, t), congrArg (fun z => Quotient.mk _ (e, z))
        (Prod.ext ht rfl)⟩
  let u (e : E) (y : S) : C ≃ₜ ↥(r ⁻¹' {Quotient.mk _ (e, y)}) :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective
      (fun c => (⟨i e y c, rfl⟩ : ↥(r ⁻¹' {Quotient.mk _ (e, y)}))) ⟨fun c c' h =>
        congrArg Prod.snd (mk_injective hfree e (congrArg Subtype.val h)), by
          rintro ⟨w, hw⟩
          induction w using Quotient.inductionOn with | h w
          obtain ⟨g, hg⟩ := Quotient.exact (show Quotient.mk _ (w.1, w.2.1) = _ from hw)
          have h1 : g • e = w.1 := congrArg Prod.fst hg
          have h2 : g • y = w.2.1 := congrArg Prod.snd hg
          refine ⟨g⁻¹ • w.2.2, Subtype.ext (Quotient.sound ⟨g⁻¹, Prod.ext ?_ (Prod.ext ?_ rfl)⟩)⟩
          · exact inv_smul_eq_iff.2 h1.symm
          · exact inv_smul_eq_iff.2 h2.symm⟩) ((i e y).continuous.subtype_mk _)
  have huK (e : E) (y : S) : u e y ⁻¹' (Subtype.val ⁻¹' K) = fibreIn φ ψ y := hiK e y
  have hub (e : E) (y : S) (k : ℕ) :=
    Cech.bijective_cohomologyMap_homeomorph M k (u e y) (huK e y)
  have hrel (y : S) {k : ℕ} (hk : k ≤ n) :
      Subsingleton (cohomology PUnit.{1} C (fibreIn φ ψ y) M k) :=
    subsingleton_cohomology_fibreIn φ ψ hinj y hn (hfib y) hk
  refine (injective_iff_map_eq_zero _).2 fun b hb => ?_
  -- a relative class
  have h0 : (cohomologyMap .rel M (n + 1) j.continuous (punit_equivariant _) (empty_subset _)).hom
      ((cohomologyMap .rel M (n + 1) r.continuous (punit_equivariant _) (empty_subset _)).hom b)
      = 0 := by
    refine (cohomologyMap_apply_comp j.continuous r.continuous (borelMap E φ hφ).continuous
      (fun a => ?_) (empty_subset _) (empty_subset _) (empty_subset _) b).trans hb
    induction a using Quotient.inductionOn with | h a
    rfl
  obtain ⟨z, hz⟩ := (exact_pairMap₁ (M := M) (n := n + 1) (B := K) hj rfl rfl rfl
    (empty_subset _) (empty_subset _) _).1 h0
  -- the restrictions to the fibres
  have hfz (y : S) (e : E) : (cohomologyMap .rel M (n + 1) (i e y).continuous (punit_equivariant _)
      (hiK e y).ge).hom z = 0 := by
    induction hm : rank y using Nat.strong_induction_on generalizing y with
    | ind m ih =>
      rcases hpath y with h | ⟨y', γ, hγ, hsub⟩
      · have := subsingleton_cohomology_fibreIn (M := M) φ ψ hinj y (Nat.succ_pos n)
          (fun k hk => (Nat.lt_succ_iff_lt_or_eq.1 hk).elim (hfib y k) fun hk => hk ▸ h) le_rfl
        exact Subsingleton.elim _ _
      · have hsub1 : fibreIn φ ψ y ⊆ fibreIn φ ψ y' := by simpa using hsub 1
        let H : (i e y).Homotopy (i e y') :=
          { toFun := fun p => i e (γ p.1) p.2
            continuous_toFun := continuous_quotient_mk'.comp
              (continuous_const.prodMk ((γ.continuous.comp continuous_fst).prodMk continuous_snd))
            map_zero_left := fun c => by change i e (γ 0) c = _; rw [γ.source]
            map_one_left := fun c => by change i e (γ 1) c = _; rw [γ.target] }
        have h1 : cohomologyMap .rel M (n + 1) (i e y).continuous (fun _ _ => rfl) (hiK e y).ge =
            cohomologyMap .rel M (n + 1) (i e y').continuous (fun _ _ => rfl)
              (hsub1.trans (hiK e y').ge) :=
          cohomologyMap_eq_of_homotopy .rel M (n + 1) H
            (fun t c hc => (hiK e (γ t)).ge (hsub t hc)) _ _
        have h2 := cohomologyMap_apply_comp (M := M) (i := n + 1) continuous_id
          (i e y').continuous (i e y').continuous (fun _ => rfl) (hiK e y').ge hsub1
          (hsub1.trans (hiK e y').ge) z
        rw [ih _ (hm ▸ hγ) y' rfl, map_zero] at h2
        exact (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h1) z).trans h2.symm
  have hz0 : z = 0 := by
    let v : ↥(r ⁻¹' univ) ≃ₜ AssocSpace G E (S × C) := Homeomorph.Set.univ _
    have hv := Cech.bijective_cohomologyMap_homeomorph M (n + 1) v
      (A := Subtype.val ⁻¹' K) (B := K) rfl
    refine hv.1 (Eq.trans ?_ (map_zero _).symm)
    refine eq_zero_of_restrict_fibres r.continuous hK r.continuous.isClosedMap isClosed_univ
      (fun k hk D hD _ => ?_) _ fun w hw => ?_
    · obtain rfl : k = n := by omega
      refine subsingleton_cohomology_preimage_of_fibres r.continuous hK r.continuous.isClosedMap hD
        fun k hk w _ => ?_
      induction w using Quotient.inductionOn with | h w
      have := hrel w.2 hk
      exact (hub w.1 w.2 k).1.subsingleton
    · induction w using Quotient.inductionOn with | h w
      refine (hub w.1 w.2 (n + 1)).1 (Eq.trans ?_ (map_zero _).symm)
      refine Eq.trans ?_ (hfz w.2 w.1)
      refine (congrArg _ (cohomologyMap_apply_comp (continuous_inclusion _) v.continuous
        continuous_subtype_val (fun _ => rfl) _ _ (fun _ h => h) z)).trans ?_
      exact cohomologyMap_apply_comp (u w.1 w.2).continuous continuous_subtype_val
        (i w.1 w.2).continuous (fun _ => rfl) _ _ _ z
  rw [hz0, map_zero] at hz
  have hq' := (bijective_borelPullback_of_fibres (E := E) (M := M) (N := n + 1) hfree q hq
    fun y k _ => ?_).2 (Nat.succ_pos n)
  · exact hq' (hz.symm.trans (map_zero _).symm)
  · have e : C ≃ₜ ↥(q ⁻¹' {y}) :=
      { toFun := fun c => ⟨(y, c), rfl⟩
        invFun := fun x => x.1.2
        left_inv := fun _ => rfl
        right_inv := fun x => Subtype.ext (Prod.ext (show x.1.1 = y from x.2).symm rfl)
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    exact isIso_pointCohomologyMap_of_homeo M e 
      (isIso_pointCohomologyMap_of_contractibleSpace M C k)

end TopComb.BoxCriterion
