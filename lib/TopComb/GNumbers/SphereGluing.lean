module

public import TopComb.ConstructibleComplexes.GluedCopies
public import TopComb.GNumbers.Basic
public import TopComb.GNumbers.HomologyBalls
public import TopComb.ManifoldFaceNumbers.HomologyManifold
public import TopComb.Rigidity.LowerBound

/-!
# Separating spheres and the replacement of a ball by a cone

Homology spheres are Gorenstein* complexes over a field `k`.

* `TopComb.GNumbers.IsSeparation d X Γ B₁ B₂`: the complex `X` is the union of `B₁` and `B₂`, these
  meet in `Γ`, and each face of dimension `d` of `Γ` is in faces of dimension `d + 1` of both.
* `TopComb.GNumbers.IsSeparation.isGorensteinStar_left`: **the replacement of a ball by a cone.** If
  `X` and `Γ` are homology spheres of dimensions `d + 1` and `d`, then the union of `B₁` and the
  cone over `Γ` is a homology sphere.
* `TopComb.GNumbers.exists_isSeparation`: **each homology sphere `Γ ⊆ X` of codimension one
  separates `X`**, for fields of characteristic two.
* `TopComb.GNumbers.IsSeparation.isSphereInClass_left`: if `Γ` is an induced subcomplex, the
  replacement does not lead out of the class of the spheres without large missing faces.
* `TopComb.GNumbers.IsSeparation.faceCount_add`, `TopComb.GNumbers.faceCount_zero_sup_coneOver`,
  `TopComb.GNumbers.faceCount_succ_sup_coneOver`: the numbers of faces.
* `TopComb.IsGorensteinStar.eq_of_le`: a homology sphere in a homology sphere of the same dimension
  is equal to it.

## References

* I. Novik, H. Zheng, *Lower bounds on the g-numbers of spheres without large missing faces*,
  arXiv:2604.16905, Section 4.1.
-/

@[expose] public section

open Finset PreAbstractSimplicialComplex TauCeti
  TauCeti.PreAbstractSimplicialComplex TopComb.SetChain TopComb.FaceRingLocalCohomology
  TopComb.GTheorem

namespace TopComb.GNumbers

/-! ### Separation in families of finite sets -/

section Sets

variable {ι : Type*} [LinearOrder ι] {k : Type*} [Field k] {S G : Set (Finset ι)} {D : ℕ}

/-- In characteristic two the boundary of a chain at a member with `D` elements is the sum of the
two coefficients of the larger members that contain it. -/
theorem bd_apply_of_pair [Fintype ι] [CharP k 2] {c : Finset ι →₀ k} (hc : supp k S (D + 1) c)
    {r : Finset ι} {v w : ι} (hvw : v ≠ w)
    (h : ∀ x, x ∉ r ∧ insert x r ∈ S ↔ x = v ∨ x = w) :
    bd k c r = c (insert v r) + c (insert w r) := by
  rw [bd_apply]
  have hs : ∀ x, sgn k (insert x r) x = 1 := fun x => by
    rw [sgn, CharTwo.neg_eq, one_pow]
  have hv := (h v).mpr (.inl rfl)
  have hw := (h w).mpr (.inr rfl)
  rw [← sum_subset (s₁ := {v, w}), sum_pair hvw, hs, hs, one_mul, one_mul]
  · intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact mem_sdiff.mpr ⟨mem_univ _, hv.1⟩
    · rw [mem_singleton.mp hx]
      exact mem_sdiff.mpr ⟨mem_univ _, hw.1⟩
  · intro x hx hx'
    have : c (insert x r) = 0 := by
      by_contra h0
      have h1 := (h x).mp ⟨(mem_sdiff.mp hx).2, ((supp_iff k).mp hc _ h0).1⟩
      exact hx' (by simpa using h1)
    rw [this, mul_zero]

/-- A function on the largest members of a sphere that has equal values at any two of them that
differ in one element is constant. -/
theorem eq_of_forall_neighbour [Fintype ι] [CharP k 2] (h : IsSphereLike k S D)
    {g : Finset ι → k} (hg : ∀ r ∈ S, #r + 1 = D → ∀ v w, v ∉ r → w ∉ r → insert v r ∈ S →
      insert w r ∈ S → g (insert v r) = g (insert w r)) {s t : Finset ι} (hs : s ∈ S) (ht : t ∈ S)
    (hsc : #s = D) (htc : #t = D) : g s = g t := by
  classical
  let c : (Finset ι → k) → Finset ι →₀ k := fun g =>
    Finsupp.equivFunOnFinite.symm fun u => if u ∈ S ∧ #u = D then g u else 0
  have hc : ∀ g u, c g u = if u ∈ S ∧ #u = D then g u else 0 := fun _ _ => rfl
  have hcyc : ∀ g : Finset ι → k, (∀ r ∈ S, #r + 1 = D → ∀ v w, v ∉ r → w ∉ r →
      insert v r ∈ S → insert w r ∈ S → g (insert v r) = g (insert w r)) →
        c g ∈ cyclesOfCard k S D := by
    intro g hg
    have hsupp : supp k S D (c g) := (supp_iff k).mpr fun u hu => by
      rw [hc] at hu
      by_contra h0
      exact hu (ite_eq_right h0)
    refine ⟨hsupp, ?_⟩
    change bd k (c g) = 0
    ext r
    rw [Finsupp.zero_apply]
    by_contra h0
    rcases D with _ | D
    · have : c g = Finsupp.single ∅ (c g ∅) := by
        ext u
        by_cases hu : u = ∅
        · rw [hu, Finsupp.single_eq_same]
        · rw [Finsupp.single_eq_of_ne hu, hc, ite_eq_right fun h1 => hu (card_eq_zero.mp h1.2)]
      rw [this, bd_single, bdFace, sum_empty, smul_zero] at h0
      exact h0 rfl
    obtain ⟨hr, hrc⟩ :=
      (supp_iff k).mp (supp_bd k (fun s hs t ht => h.isLowerSet ht hs) hsupp) r h0
    obtain ⟨v, w, hvw, h1⟩ := exists_pair_insert h hr hrc
    have hv := (h1 v).mpr (.inl rfl)
    have hw := (h1 w).mpr (.inr rfl)
    rw [bd_apply_of_pair hsupp hvw h1, hc, hc, ite_eq_left ⟨hv.2, by
      rw [card_insert_of_notMem hv.1, hrc]⟩, ite_eq_left ⟨hw.2, by
      rw [card_insert_of_notMem hw.1, hrc]⟩, hg r hr (by omega) v w hv.1 hw.1 hv.2 hw.2,
      CharTwo.add_self_eq_zero] at h0
    exact h0 rfl
  have h1 := h.finrank_cycles ∅ h.empty_mem
  rw [Leray.link_empty, card_empty] at h1
  have hone : c (fun _ => 1) ≠ 0 := fun h0 => by
    have := DFunLike.congr_fun h0 s
    rw [hc, ite_eq_left ⟨hs, hsc⟩] at this
    exact one_ne_zero this
  obtain ⟨a, ha⟩ := (finrank_eq_one_iff_of_ne_zero'
    (⟨_, hcyc (fun _ => 1) fun _ _ _ _ _ _ _ _ _ => rfl⟩ : cyclesOfCard k S (D - 0))
    fun h0 => hone (congrArg Subtype.val h0)).mp h1 ⟨_, hcyc g hg⟩
  have ha' : ∀ u ∈ S, #u = D → g u = a := by
    intro u hu huc
    have h2 := DFunLike.congr_fun (congrArg Subtype.val ha) u
    change a * c (fun _ => 1) u = c g u at h2
    rw [hc, hc, ite_eq_left ⟨hu, huc⟩, ite_eq_left ⟨hu, huc⟩, mul_one] at h2
    exact h2.symm
  rw [ha' s hs hsc, ha' t ht htc]

/-- **Separation.** A sphere `G` in a sphere `S` of dimension one more separates it: `S` is the
union of two families that meet in `G`, and each largest member of `G` is in a larger member of
each of them. The fundamental cycle of `G` modulo two is the boundary of a chain `c`, and the two
sides consist of the subsets of the largest members of `S` with the two values of `c`. -/
theorem exists_separation [Finite ι] [CharP k 2] (h : IsSphereLike k S (D + 1))
    (hG : IsSphereLike k G D) (hD : 1 ≤ D) (hGS : G ⊆ S) :
    ∃ S₁ S₂ : Set (Finset ι), IsLowerSet S₁ ∧ IsLowerSet S₂ ∧ S₁ ∪ S₂ = S ∧ S₁ ∩ S₂ = G ∧
      (∀ σ ∈ G, #σ = D → ∃ τ ∈ S₁, σ ⊆ τ ∧ #τ = D + 1) ∧
        ∀ σ ∈ G, #σ = D → ∃ τ ∈ S₂, σ ⊆ τ ∧ #τ = D + 1 := by
  classical
  have := Fintype.ofFinite ι
  -- The fundamental cycle of `G` modulo two is a boundary.
  let e : Finset ι →₀ k := Finsupp.equivFunOnFinite.symm fun u => if u ∈ G ∧ #u = D then 1 else 0
  have he : ∀ u, e u = if u ∈ G ∧ #u = D then 1 else 0 := fun _ => rfl
  have hesupp : supp k G D e := (supp_iff k).mpr fun u hu => by
    rw [he] at hu
    by_contra h0
    exact hu (ite_eq_right h0)
  have hbe : bd k e = 0 := by
    obtain ⟨D, rfl⟩ := Nat.exists_eq_add_of_le' hD
    ext r
    rw [Finsupp.zero_apply]
    by_contra h0
    obtain ⟨hr, hrc⟩ :=
      (supp_iff k).mp (supp_bd k (fun s hs t ht => hG.isLowerSet ht hs) hesupp) r h0
    obtain ⟨v, w, hvw, h1⟩ := exists_pair_insert hG hr hrc
    have hv := (h1 v).mpr (.inl rfl)
    have hw := (h1 w).mpr (.inr rfl)
    rw [bd_apply_of_pair hesupp hvw h1, he, he, ite_eq_left ⟨hv.2, by
      rw [card_insert_of_notMem hv.1, hrc]⟩, ite_eq_left ⟨hw.2, by
      rw [card_insert_of_notMem hw.1, hrc]⟩, CharTwo.add_self_eq_zero] at h0
    exact h0 rfl
  have hac := h.acyc ∅ h.empty_mem D (by rw [card_empty]; omega)
  rw [Leray.link_empty] at hac
  obtain ⟨c, hc, hbc⟩ := hac e (supp_mono k hGS hesupp) hbe
  have hridge : ∀ r ∈ S, #r = D → ∀ v w, v ≠ w → v ∉ r → w ∉ r → insert v r ∈ S →
      insert w r ∈ S → c (insert v r) + c (insert w r) = if r ∈ G then 1 else 0 := by
    intro r hr hrc v w hvw hv hw hvS hwS
    obtain ⟨v', w', hvw', h1⟩ := exists_pair_insert h hr hrc
    have h2 := bd_apply_of_pair hc hvw' h1
    rw [hbc, he] at h2
    simp only [hrc, and_true] at h2
    rw [h2]
    rcases (h1 v).mp ⟨hv, hvS⟩ with rfl | rfl <;> rcases (h1 w).mp ⟨hw, hwS⟩ with rfl | rfl
    · exact absurd rfl hvw
    · rfl
    · exact add_comm _ _
    · exact absurd rfl hvw
  -- A linear functional over the prime field.
  let _ : Algebra (ZMod 2) k := ZMod.algebra k 2
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one (ZMod 2) (one_ne_zero (α := k))
  let P : ZMod 2 → Set (Finset ι) := fun a => {σ | ∃ τ ∈ S, σ ⊆ τ ∧ #τ = D + 1 ∧ f (c τ) = a}
  have hP : ∀ a, IsLowerSet (P a) := fun a s t hts ⟨τ, h1, h2, h3⟩ => ⟨τ, h1, hts.trans h2, h3⟩
  have hPS : ∀ a, P a ⊆ S := fun a s ⟨τ, h1, h2, _⟩ => h.isLowerSet h2 h1
  -- A member of `G` with `D` elements is in a largest face of each side.
  have hside : ∀ a, ∀ σ ∈ G, #σ = D → ∃ τ ∈ P a, σ ⊆ τ ∧ #τ = D + 1 := by
    intro a σ hσ hσc
    obtain ⟨v, w, hvw, h1⟩ := exists_pair_insert h (hGS hσ) hσc
    have hv := (h1 v).mpr (.inl rfl)
    have hw := (h1 w).mpr (.inr rfl)
    have h2 := congrArg f (hridge σ (hGS hσ) hσc v w hvw hv.1 hw.1 hv.2 hw.2)
    rw [ite_eq_left hσ, map_add, hf] at h2
    have hcv : #(insert v σ) = D + 1 := by rw [card_insert_of_notMem hv.1, hσc]
    have hcw : #(insert w σ) = D + 1 := by rw [card_insert_of_notMem hw.1, hσc]
    have h3 : ∀ x y a : ZMod 2, x + y = 1 → x = a ∨ y = a := by decide
    rcases h3 _ _ a h2 with h4 | h4
    · exact ⟨_, ⟨_, hv.2, Subset.rfl, hcv, h4⟩, subset_insert _ _, hcv⟩
    · exact ⟨_, ⟨_, hw.2, Subset.rfl, hcw, h4⟩, subset_insert _ _, hcw⟩
  have hGP : ∀ a, G ⊆ P a := by
    intro a σ hσ
    obtain ⟨ρ, hρ, hσρ, hρc⟩ := exists_subset_card_eq hG hσ
    obtain ⟨τ, hτ, hρτ, -⟩ := hside a ρ hρ hρc
    exact hP a (hσρ.trans hρτ) hτ
  refine ⟨P 1, P 0, hP 1, hP 0, Set.Subset.antisymm (Set.union_subset (hPS 1) (hPS 0)) ?_,
    Set.Subset.antisymm ?_ (Set.subset_inter (hGP 1) (hGP 0)), hside 1, hside 0⟩
  · intro σ hσ
    obtain ⟨τ, hτ, hστ, hτc⟩ := exists_subset_card_eq h hσ
    have h3 : ∀ x : ZMod 2, x = 1 ∨ x = 0 := by decide
    exact (h3 (f (c τ))).imp (fun h4 => ⟨τ, hτ, hστ, hτc, h4⟩) fun h4 => ⟨τ, hτ, hστ, hτc, h4⟩
  · -- The function is constant on the largest faces that contain a face outside `G`.
    rintro σ ⟨⟨τ, hτ, hστ, hτc, h1⟩, ⟨τ', hτ', hστ', hτc', h0⟩⟩
    by_contra hσG
    have hσS := h.isLowerSet hστ hτ
    have hl := h.link hσS
    have hmem : ∀ {τ : Finset ι}, τ ∈ S → σ ⊆ τ → #τ = D + 1 →
        τ \ σ ∈ Leray.link S σ ∧ #(τ \ σ) = D + 1 - #σ ∧ τ \ σ ∪ σ = τ := fun hτ hs hc => by
      have h3 := sdiff_union_of_subset hs
      exact ⟨⟨sdiff_disjoint, by rwa [h3]⟩, by rw [card_sdiff_of_subset hs, hc], h3⟩
    obtain ⟨m₁, m₂, m₃⟩ := hmem hτ hστ hτc
    obtain ⟨n₁, n₂, n₃⟩ := hmem hτ' hστ' hτc'
    have h3 := eq_of_forall_neighbour hl (g := fun ρ => c (ρ ∪ σ)) (fun r hr hrc v w hv hw
        hvS hwS => by
      by_cases hvw : v = w
      · rw [hvw]
      have h4 : ∀ {x}, x ∉ r → insert x r ∈ Leray.link S σ → x ∉ r ∪ σ := fun {x} hx h5 h6 =>
        (mem_union.mp h6).elim hx fun h7 => disjoint_left.mp h5.1 (mem_insert_self x r) h7
      have h5 := hridge (r ∪ σ) hr.2 (by
        rw [card_union_of_disjoint hr.1]
        omega) v w hvw (h4 hv hvS) (h4 hw hwS) (by rw [← insert_union]; exact hvS.2)
        (by rw [← insert_union]; exact hwS.2)
      rw [ite_eq_right fun h6 => hσG (hG.isLowerSet subset_union_right h6), ← insert_union,
        ← insert_union] at h5
      exact CharTwo.add_eq_zero.mp h5) m₁ n₁ m₂ n₂
    simp only [m₃, n₃] at h3
    rw [h3, h0] at h1
    exact zero_ne_one h1

end Sets

/-! ### Cones and separations -/

section Complexes

variable {ι : Type*} [DecidableEq ι] {X Δ Γ B₁ B₂ : PreAbstractSimplicialComplex ι} {d j : ℕ}
  {v : ι}

/-- The cone with the apex `v` over the complex `Γ`: the nonempty sets `s` such that `s \ {v}` is a
face of `Γ` or empty. -/
def coneOver (v : ι) (Γ : PreAbstractSimplicialComplex ι) : PreAbstractSimplicialComplex ι where
  faces := {s | s.Nonempty ∧ s.erase v ∈ augFaces Γ}
  isRelLowerSet_faces := fun _ hs => ⟨hs.1, fun _ hts ht =>
    ⟨ht, augFaces_down _ hs.2 _ (erase_subset_erase v hts)⟩⟩

theorem mem_coneOver {s : Finset ι} :
    s ∈ coneOver v Γ ↔ s.Nonempty ∧ s.erase v ∈ augFaces Γ := Iff.rfl

theorem augFaces_coneOver : augFaces (coneOver v Γ) = {s | s.erase v ∈ augFaces Γ} := by
  ext s
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp [empty_mem_augFaces]
  · rw [mem_augFaces_of_nonempty hs, mem_coneOver, and_iff_right hs]
    rfl

/-- The faces of a cone without the apex are the faces of the base. -/
theorem mem_coneOver_of_notMem {s : Finset ι} (hs : v ∉ s) : s ∈ coneOver v Γ ↔ s ∈ Γ := by
  rw [mem_coneOver, erase_eq_of_notMem hs]
  exact ⟨fun h => (mem_augFaces_of_nonempty h.1).mp h.2,
    fun h => ⟨(Γ.isRelLowerSet_faces h).1, .inr h⟩⟩

/-- **Separations.** The complex `X` is the union of the subcomplexes `B₁` and `B₂`, their
intersection is `Γ`, and each face with `d + 1` vertices of `Γ` lies in a face with `d + 2` vertices
of `B₁` and in one of `B₂`. -/
structure IsSeparation (d : ℕ) (X Γ B₁ B₂ : PreAbstractSimplicialComplex ι) : Prop where
  sup_eq : B₁ ⊔ B₂ = X
  inf_eq : B₁ ⊓ B₂ = Γ
  exists_left : ∀ σ ∈ Γ, #σ = d + 1 → ∃ τ ∈ B₁, σ ⊆ τ ∧ #τ = d + 2
  exists_right : ∀ σ ∈ Γ, #σ = d + 1 → ∃ τ ∈ B₂, σ ⊆ τ ∧ #τ = d + 2

namespace IsSeparation

omit [DecidableEq ι] in
theorem symm (h : IsSeparation d X Γ B₁ B₂) : IsSeparation d X Γ B₂ B₁ :=
  ⟨by rw [sup_comm, h.sup_eq], by rw [inf_comm, h.inf_eq], h.exists_right, h.exists_left⟩

omit [DecidableEq ι] in
theorem mem_iff (h : IsSeparation d X Γ B₁ B₂) {s : Finset ι} : s ∈ X ↔ s ∈ B₁ ∨ s ∈ B₂ := by
  rw [← h.sup_eq]
  exact mem_sup

omit [DecidableEq ι] in
theorem mem_iff' (h : IsSeparation d X Γ B₁ B₂) {s : Finset ι} : s ∈ Γ ↔ s ∈ B₁ ∧ s ∈ B₂ := by
  rw [← h.inf_eq]
  exact mem_inf

/-- **The replacement of a ball by a cone.** Let the homology sphere `X` of dimension `d + 1` be the
union of `B₁` and `B₂`, which meet in a homology sphere `Γ` of dimension `d` as in
`TopComb.GNumbers.IsSeparation`. If `v` is not a vertex of `B₁`, the union of `B₁` and the cone over
`Γ` with the apex `v` is a homology sphere of dimension `d + 1`. -/
theorem isGorensteinStar_left {k : Type*} [Field k] [Finite ι] (h : IsSeparation d X Γ B₁ B₂)
    (hX : IsGorensteinStar k X (d + 1)) (hΓ : IsGorensteinStar k Γ d) (hv : {v} ∉ B₁) :
    IsGorensteinStar k (B₁ ⊔ coneOver v Γ) (d + 1) := by
  have := Fintype.ofFinite ι
  obtain ⟨o⟩ := exists_linearOrder ι
  obtain rfl := Subsingleton.elim ‹DecidableEq ι› o.toDecidableEq
  rw [← isSphereLike_augFaces_iff] at hX hΓ ⊢
  have hv₁ : ∀ s ∈ augFaces B₁, v ∉ s := fun s hs hvs => by
    have hs' := (mem_augFaces_of_nonempty ⟨v, hvs⟩).mp hs
    exact hv ((B₁.isRelLowerSet_faces hs').2 (singleton_subset_iff.mpr hvs) (singleton_nonempty v))
  have hinter : augFaces B₁ ∩ augFaces B₂ = augFaces Γ := by rw [← augFaces_inf, h.inf_eq]
  have hex : ∀ {B : PreAbstractSimplicialComplex ι}, (∀ σ ∈ Γ, #σ = d + 1 → ∃ τ ∈ B, σ ⊆ τ ∧
      #τ = d + 2) → ∀ σ ∈ augFaces Γ, #σ = d + 1 → ∃ τ ∈ augFaces B, σ ⊆ τ ∧ #τ = d + 1 + 1 := by
    intro B hB σ hσ hc
    obtain ⟨τ, hτ, h1⟩ := hB σ ((mem_augFaces_of_nonempty (card_pos.mp (by omega))).mp hσ) hc
    exact ⟨τ, .inr hτ, h1⟩
  rw [← h.sup_eq, augFaces_sup_eq_union] at hX
  have hB := isBallLike_of_union hX hΓ (fun _ _ ht hs => augFaces_down _ hs _ ht)
    (fun _ _ ht hs => augFaces_down _ hs _ ht) hinter (hex h.exists_left) (hex h.exists_right)
  rw [augFaces_sup_eq_union, augFaces_coneOver]
  refine hB.union (isBallLike_cone hΓ fun s hs => hv₁ s (hB.subset hs)) hΓ ?_
  ext s
  constructor
  · rintro ⟨h1, h2⟩
    rwa [Set.mem_ofPred_eq, erase_eq_of_notMem (hv₁ s h1)] at h2
  · intro h1
    refine ⟨hB.subset h1, ?_⟩
    rwa [Set.mem_ofPred_eq, erase_eq_of_notMem (hv₁ s (hB.subset h1))]

end IsSeparation

/-- **Separation.** Let `k` be a field of characteristic two, `X` a homology sphere of dimension
`d + 1` over `k` and `Γ` a subcomplex that is a homology sphere of dimension `d`. Then `X` is the
union of two subcomplexes that meet in `Γ`, and each largest face of `Γ` is in a larger face of each
of them. -/
theorem exists_isSeparation {k : Type*} [Field k] [CharP k 2] [Finite ι]
    (hX : IsGorensteinStar k X (d + 1)) (hΓ : IsGorensteinStar k Γ d) (hle : Γ ≤ X) :
    ∃ B₁ B₂, IsSeparation d X Γ B₁ B₂ := by
  have := Fintype.ofFinite ι
  obtain ⟨o⟩ := exists_linearOrder ι
  obtain rfl := Subsingleton.elim ‹DecidableEq ι› o.toDecidableEq
  rw [← isSphereLike_augFaces_iff] at hX hΓ
  obtain ⟨S₁, S₂, hd₁, hd₂, hunion, hinter, h₁, h₂⟩ :=
    exists_separation hX hΓ (Nat.succ_pos d) (augFaces_mono hle)
  let C : ∀ S : Set (Finset ι), IsLowerSet S → PreAbstractSimplicialComplex ι := fun S hS =>
    { faces := {s | s.Nonempty ∧ s ∈ S}
      isRelLowerSet_faces := fun _ hs => ⟨hs.1, fun _ hts ht => ⟨ht, hS hts hs.2⟩⟩ }
  have hC : ∀ S hS s, s ∈ C S hS ↔ s.Nonempty ∧ s ∈ S := fun _ _ _ => Iff.rfl
  have hex : ∀ S hS, (∀ σ ∈ augFaces Γ, #σ = d + 1 → ∃ τ ∈ S, σ ⊆ τ ∧ #τ = d + 1 + 1) →
      ∀ σ ∈ Γ, #σ = d + 1 → ∃ τ ∈ C S hS, σ ⊆ τ ∧ #τ = d + 2 := by
    intro S hS h σ hσ hc
    obtain ⟨τ, hτ, h1, h2⟩ := h σ (.inr hσ) hc
    exact ⟨τ, (hC S hS τ).mpr ⟨card_pos.mp (by omega), hτ⟩, h1, h2⟩
  refine ⟨C S₁ hd₁, C S₂ hd₂, SetLike.ext fun s => ?_, SetLike.ext fun s => ?_,
    hex S₁ hd₁ h₁, hex S₂ hd₂ h₂⟩
  · rw [PreAbstractSimplicialComplex.mem_sup, hC S₁ hd₁, hC S₂ hd₂, ← and_or_left]
    change _ ∧ s ∈ S₁ ∪ S₂ ↔ _
    rw [hunion]
    exact ⟨fun h => (mem_augFaces_of_nonempty h.1).mp h.2,
      fun h => ⟨(X.isRelLowerSet_faces h).1, .inr h⟩⟩
  · rw [PreAbstractSimplicialComplex.mem_inf, hC S₁ hd₁, hC S₂ hd₂, ← and_and_left]
    change _ ∧ s ∈ S₁ ∩ S₂ ↔ _
    rw [hinter]
    exact ⟨fun h => (mem_augFaces_of_nonempty h.1).mp h.2,
      fun h => ⟨(Γ.isRelLowerSet_faces h).1, .inr h⟩⟩

/-- A homology sphere that is a subcomplex of a homology sphere of the same dimension is equal to
it. -/
theorem _root_.TopComb.IsGorensteinStar.eq_of_le {k : Type*} [Field k] [Finite ι]
    {K L : PreAbstractSimplicialComplex ι} (hK : IsGorensteinStar k K d)
    (hL : IsGorensteinStar k L d) (hle : K ≤ L) : K = L := by
  have := Fintype.ofFinite ι
  refine le_antisymm hle fun s hs => ?_
  obtain ⟨t, ht, hst, hc⟩ := isPure_iff.mp hL.isPure s hs
  obtain ⟨o⟩ := exists_linearOrder ι
  obtain rfl := Subsingleton.elim ‹DecidableEq ι› o.toDecidableEq
  rw [← isSphereLike_augFaces_iff] at hK hL
  have h1 := mem_of_subset_of_card_eq hK hL (augFaces_mono hle) (.inr ht) hc
  have hne := (L.isRelLowerSet_faces hs).1
  exact (K.isRelLowerSet_faces ((mem_augFaces_of_nonempty (hne.mono hst)).mp h1)).2 hst hne

/-! ### Missing faces -/

/-- Let `Γ` be an induced subcomplex of the sphere `Δ` in the class `S(j, d + 1)`, `j ≥ 1`, and let
`Γ` be a homology sphere that separates `Δ` into `B₁` and `B₂`. Then the union of `B₁` and the cone
over `Γ` is in the class `S(j, d + 1)`. -/
theorem IsSeparation.isSphereInClass_left {k : Type*} [Field k] [Finite ι]
    (hs : IsSeparation d Δ Γ B₁ B₂) (hj : 1 ≤ j) (h : IsSphereInClass k j (d + 1) Δ)
    (hΓ : IsGorensteinStar k Γ d) (hind : ∀ s ∈ Δ, (∀ x ∈ s, {x} ∈ Γ) → s ∈ Γ) (hv : {v} ∉ B₁) :
    IsSphereInClass k j (d + 1) (B₁ ⊔ coneOver v Γ) := by
  refine ⟨hs.isGorensteinStar_left h.isGorensteinStar hΓ hv, fun t ht => ?_⟩
  have hΓ₁ : ∀ {s}, s ∈ Γ → s ∈ B₁ := fun h => (hs.mem_iff'.mp h).1
  have hB : ∀ {s}, v ∉ s → s ∈ augFaces (B₁ ⊔ coneOver v Γ) → s ∈ augFaces B₁ := by
    rintro s hvs (h1 | h1)
    · exact .inl h1
    · refine .inr ((mem_sup.mp h1).elim id fun h2 => hΓ₁ ((mem_coneOver_of_notMem hvs).mp h2))
  have hBv : ∀ {s}, v ∈ s → s ∉ B₁ := fun {s} hvs h1 =>
    hv ((B₁.isRelLowerSet_faces h1).2 (singleton_subset_iff.mpr hvs) (singleton_nonempty v))
  by_contra! hc
  by_cases hvt : v ∈ t
  · -- Then `t \ {v}` is a face of `Δ` and its vertices are in `Γ`.
    have hcard := card_erase_add_one hvt
    have hG : t.erase v ∈ Δ := by
      have h1 := hB (notMem_erase v t) (ht.2 _ (erase_ssubset hvt))
      exact hs.mem_iff.mpr (.inl ((mem_augFaces_of_nonempty (card_pos.mp (by omega))).mp h1))
    refine ht.1 (.inr (mem_sup.mpr (.inr ⟨⟨v, hvt⟩, .inr (hind _ hG fun x hx => ?_)⟩)))
    have hxv := ne_of_mem_erase hx
    have h2 : {v, x} ⊂ t := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨insert_subset hvt (singleton_subset_iff.mpr
        (mem_of_mem_erase hx)), fun h3 => ?_⟩
      rw [← h3, card_pair hxv.symm] at hc
      omega
    have h3 := (mem_augFaces_of_nonempty (insert_nonempty _ _)).mp (ht.2 _ h2)
    have h4 := ((mem_sup.mp h3).resolve_left (hBv (mem_insert_self _ _))).2
    rw [erase_insert (by simpa using hxv.symm)] at h4
    exact (mem_augFaces_of_nonempty (singleton_nonempty x)).mp h4
  · have htB : t ∉ augFaces B₁ := fun h1 =>
      ht.1 (h1.imp id fun h2 => mem_sup.mpr (.inl h2))
    have hsub : ∀ s ⊂ t, s ∈ augFaces B₁ := fun s hst =>
      hB (fun h1 => hvt (hst.subset h1)) (ht.2 s hst)
    by_cases htΔ : t ∈ augFaces Δ
    · rcases htΔ with rfl | htΔ
      · exact htB (.inl rfl)
      have ht₂ := (hs.mem_iff.mp htΔ).resolve_left fun h1 => htB (.inr h1)
      refine htB (.inr (hΓ₁ (hind t htΔ fun x hx => hs.mem_iff'.mpr ⟨?_, ?_⟩)))
      · refine (mem_augFaces_of_nonempty (singleton_nonempty x)).mp (hsub _ ?_)
        refine Finset.ssubset_iff_subset_ne.mpr ⟨singleton_subset_iff.mpr hx, fun h3 => ?_⟩
        rw [← h3, card_singleton] at hc
        omega
      · exact (B₂.isRelLowerSet_faces ht₂).2 (singleton_subset_iff.mpr hx) (singleton_nonempty x)
    · have := h.card_le_of_isMissingFace t ⟨htΔ, fun s hst => (hsub s hst).imp id fun h1 =>
        hs.mem_iff.mpr (.inl h1)⟩
      omega

/-! ### Numbers of faces -/

/-- The number `g_2` in terms of the numbers of vertices and edges. -/
theorem gNumber_two_eq {ι : Type*} (K : PreAbstractSimplicialComplex ι) {n : ℕ} (hn : 2 ≤ n) :
    gNumber K n 2 = K.faceCount 1 - n * K.faceCount 0 + ((n + 1).choose 2 : ℕ) := by
  rw [gNumber, Rigidity.hNumber_two hn, hNumber_one (by omega), Nat.choose_succ_succ' n 1,
    Nat.choose_one_right]
  push_cast
  ring

omit [DecidableEq ι] in
theorem IsSeparation.faceCount_add [Finite ι] (h : IsSeparation d X Γ B₁ B₂) (i : ℕ) :
    X.faceCount i + Γ.faceCount i = B₁.faceCount i + B₂.faceCount i := by
  have h1 : {s | s ∈ X ∧ #s = i + 1} = {s | s ∈ B₁ ∧ #s = i + 1} ∪ {s | s ∈ B₂ ∧ #s = i + 1} :=
    Set.ext fun s => by
      change _ ∧ _ ↔ (_ ∧ _) ∨ (_ ∧ _)
      rw [h.mem_iff, or_and_right]
  have h2 : {s | s ∈ Γ ∧ #s = i + 1} = {s | s ∈ B₁ ∧ #s = i + 1} ∩ {s | s ∈ B₂ ∧ #s = i + 1} :=
    Set.ext fun s => by
      change _ ∧ _ ↔ (_ ∧ _) ∧ (_ ∧ _)
      rw [h.mem_iff', and_and_right]
  rw [faceCount_def, faceCount_def, faceCount_def, faceCount_def, h1, h2]
  exact Set.ncard_union_add_ncard_inter _ _

/-- The number of vertices after the attachment of a cone. -/
theorem faceCount_zero_sup_coneOver [Finite ι] (hle : Γ ≤ B₁) (hv : {v} ∉ B₁) :
    (B₁ ⊔ coneOver v Γ).faceCount 0 = B₁.faceCount 0 + 1 := by
  rw [faceCount_def, faceCount_def]
  have h1 : {s | s ∈ B₁ ⊔ coneOver v Γ ∧ #s = 0 + 1} = insert {v} {s | s ∈ B₁ ∧ #s = 0 + 1} := by
    ext s
    change s ∈ B₁ ⊔ coneOver v Γ ∧ _ ↔ s = {v} ∨ s ∈ B₁ ∧ _
    rw [mem_sup]
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨x, rfl⟩ := card_eq_one.mp h2
      by_cases hx : x = v
      · exact .inl (by rw [hx])
      · refine .inr ⟨h1.elim id fun h3 => hle ?_, h2⟩
        exact (mem_coneOver_of_notMem (by simpa using Ne.symm hx)).mp h3
    · rintro (rfl | h1)
      · refine ⟨.inr ⟨singleton_nonempty v, .inl ?_⟩, card_singleton v⟩
        rw [erase_singleton]
      · exact ⟨.inl h1.1, h1.2⟩
  rw [h1, Set.ncard_insert_of_notMem (fun h2 : _ ∧ _ => hv h2.1) (Set.toFinite _)]

/-- The numbers of the other faces after the attachment of a cone. -/
theorem faceCount_succ_sup_coneOver [Finite ι] (hle : Γ ≤ B₁) (hv : {v} ∉ B₁) (i : ℕ) :
    (B₁ ⊔ coneOver v Γ).faceCount (i + 1) = B₁.faceCount (i + 1) + Γ.faceCount i := by
  have hB : ∀ {s}, s ∈ B₁ → v ∉ s := fun {s} h1 hvs =>
    hv ((B₁.isRelLowerSet_faces h1).2 (singleton_subset_iff.mpr hvs) (singleton_nonempty v))
  rw [faceCount_def, faceCount_def, faceCount_def]
  have h1 : {s | s ∈ B₁ ⊔ coneOver v Γ ∧ #s = i + 1 + 1} =
      {s | s ∈ B₁ ∧ #s = i + 1 + 1} ∪ insert v '' {s | s ∈ Γ ∧ #s = i + 1} := by
    ext s
    change s ∈ B₁ ⊔ coneOver v Γ ∧ _ ↔ (s ∈ B₁ ∧ _) ∨ _
    rw [mem_sup]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases hvs : v ∈ s
      · have h3 := (h1.resolve_left fun h => hB h hvs).2
        have h4 := card_erase_add_one hvs
        refine .inr ⟨s.erase v, ⟨(mem_augFaces_of_nonempty (card_pos.mp (by omega))).mp h3, by
          omega⟩, insert_erase hvs⟩
      · exact .inl ⟨h1.elim id fun h3 => hle ((mem_coneOver_of_notMem hvs).mp h3), h2⟩
    · rintro (h1 | ⟨t, ⟨h1, h2⟩, rfl⟩)
      · exact ⟨.inl h1.1, h1.2⟩
      · have h3 := hB (hle h1)
        refine ⟨.inr ⟨insert_nonempty _ _, ?_⟩, by rw [card_insert_of_notMem h3, h2]⟩
        rw [erase_insert h3]
        exact .inr h1
  rw [h1, Set.ncard_union_eq, Set.InjOn.ncard_image]
  · intro s hs t ht hst
    rw [← erase_insert (hB (hle hs.1)), ← erase_insert (hB (hle ht.1)), hst]
  · refine Set.disjoint_left.mpr ?_
    rintro s hs ⟨t, -, rfl⟩
    exact hB hs.1 (mem_insert_self _ _)

end Complexes

end TopComb.GNumbers
