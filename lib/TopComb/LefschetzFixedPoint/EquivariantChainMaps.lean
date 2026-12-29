module

public import TopComb.LefschetzFixedPoint.ChainMaps
public import TopComb.LefschetzFixedPoint.SimplicialTrace
public import Mathlib.Algebra.Group.Action.Pointwise.Finset

@[expose] public section

/-!
# Equivariant chain maps of free simplicial complexes

Let a finite group `G` act on the vertices of a simplicial complex `K` such that `g • s` is a face
for every face `s`. Then `g` acts on the simplicial chains by the chain map of the vertex map
`v ↦ g • v`, with the signs that compare the orders of the vertices.

## Main definitions and results

* `TopComb.IsFreeSimplicialGComplex`: free `G`-simplicial complexes, where no element `g ≠ 1` maps a
  nonempty face to itself.
* `TopComb.IsFreeSimplicialGComplex.exists_equivariant_chainMap`: if `L` is a free `G`-simplicial
  complex and the reduced homology of the `G`-simplicial complex `K` vanishes in low dimensions,
  then there is an equivariant chain map from `L` to `K` in these dimensions.
* `TopComb.IsFreeSimplicialGComplex.card_dvd_chainTrace`: the traces of an equivariant chain map of
  a finite free `G`-simplicial complex to itself are divisible by the order of `G`.

## References

* P. C. Pramanik, *A combinatorial Dold theorem with a combinatorial proof*, arXiv:2612.13068.
-/

noncomputable section

open Finset Finsupp PreAbstractSimplicialComplex
open scoped Pointwise

namespace TopComb

open SetChain

/-! ### Chain maps of injective vertex maps -/

section Injective

variable {α β : Type*} [LinearOrder α] [LinearOrder β] (R : Type*) [CommRing R] {f : α → β}

/-- An injective vertex map sends a face to its image with a sign, which also describes the
coefficients of the images of all chains. -/
theorem exists_sign_chainMap (hf : Function.Injective f) (s : Finset α) : ∃ ε : R, ε * ε = 1 ∧
    chainMap R f (single s 1) = ε • single (s.image f) 1 ∧
      ∀ c, chainMap R f c (s.image f) = ε * c s := by
  have hl : ∀ s : Finset α, ((s.sort (· ≤ ·)).map f).toFinset = s.image f := fun s => by
    ext x
    simp
  have h₁ : ∀ s : Finset α, chainMap R f (single s 1) =
      oriented R ((s.sort (· ≤ ·)).map f) (s.image f) • single (s.image f) 1 := fun s => by
    conv_lhs => rw [chainMap_single, one_smul, oriented_eq_smul, hl]
  refine ⟨_, ?_, h₁ s, fun c => ?_⟩
  · have := oriented_apply_toFinset_eq_or R ((sort_nodup s (· ≤ ·)).map hf)
    rw [hl] at this
    rcases this with h | h <;> simp [h]
  · induction c using Finsupp.induction_linear with
    | zero => simp
    | add c d hc hd => rw [map_add, Finsupp.add_apply, hc, hd, Finsupp.add_apply, mul_add]
    | single t r =>
      rw [← smul_single_one, map_smul, h₁, Finsupp.smul_apply, Finsupp.smul_apply,
        Finsupp.smul_apply]
      by_cases hts : t = s
      · subst hts
        simp [mul_comm]
      · rw [single_eq_of_ne' hts, single_eq_of_ne' fun h => hts (image_injective hf h)]
        simp

end Injective

/-! ### Free simplicial complexes with a group action -/

variable {G : Type*} [Group G] {ι κ : Type*} [MulAction G ι] [MulAction G κ]

variable (G) in
/-- **Free `G`-simplicial complexes**: the group `G` acts on the vertices, the set `g • s` is a face
for every face `s` and every `g`, and `g • s ≠ s` for every face `s` and every `g ≠ 1`. Faces are
nonempty. -/
structure IsFreeSimplicialGComplex [DecidableEq ι] (K : PreAbstractSimplicialComplex ι) : Prop where
  /-- The translates of faces are faces. -/
  smul_mem : ∀ (g : G), ∀ s ∈ K, g • s ∈ K
  /-- No element `g ≠ 1` maps a face to itself. -/
  smul_ne : ∀ g : G, g ≠ 1 → ∀ s ∈ K, g • s ≠ s

/-- A set on which a group acts freely has a subset that contains exactly one element of every
orbit. -/
theorem exists_transversal {X : Type*} [MulAction G X] {A : Set X}
    (hfree : ∀ g : G, g ≠ 1 → ∀ x ∈ A, g • x ≠ x) :
    ∃ T : Set X, ∀ x ∈ A, ∃! g : G, g⁻¹ • x ∈ T := by
  let q : X → X := fun x => (Quotient.mk (MulAction.orbitRel G X) x).out
  have hq : ∀ (g : G) x, q (g • x) = q x := fun g x => by
    simp only [q]
    congr 1
    exact Quotient.sound (MulAction.orbitRel_apply.2 (MulAction.mem_orbit x g))
  refine ⟨{x | q x = x}, fun x hx => ?_⟩
  obtain ⟨a, ha⟩ := MulAction.mem_orbit_iff.1 (MulAction.mem_orbit_symm.1
    (MulAction.orbitRel_apply.1 (Quotient.mk_out (s := MulAction.orbitRel G X) x)))
  change a • q x = x at ha
  have hinv : a⁻¹ • x = q x := by rw [inv_smul_eq_iff, ha]
  refine ⟨a, (hq _ _).trans hinv.symm, fun g hg => ?_⟩
  have hg : q x = g⁻¹ • x := (hq _ _).symm.trans hg
  by_contra hne
  refine hfree (g * a⁻¹) (fun h => hne (mul_inv_eq_one.1 h)) x hx ?_
  rw [mul_smul, hinv, hg, smul_inv_smul]

section Action

variable [LinearOrder ι] (R : Type*) [CommRing R]

/-- The action of a group element on the simplicial chains. -/
def smulChain (g : G) : (Finset ι →₀ R) →ₗ[R] (Finset ι →₀ R) := chainMap R (g • ·)

variable {R}

theorem smulChain_mul (g h : G) (c : Finset ι →₀ R) :
    smulChain R (g * h) c = smulChain R g (smulChain R h c) := by
  rw [smulChain, smulChain, smulChain, chainMap_comp]
  congr 2
  exact funext fun v => mul_smul g h v

theorem smulChain_smulChain_inv (g : G) (c : Finset ι →₀ R) :
    smulChain R g (smulChain R g⁻¹ c) = c := by
  rw [← smulChain_mul, mul_inv_cancel, smulChain, show ((1 : G) • · : ι → ι) = id from
    funext (one_smul G), chainMap_id]

theorem bd_smulChain (g : G) (c : Finset ι →₀ R) :
    bd R (smulChain R g c) = smulChain R g (bd R c) := bd_chainMap R (MulAction.injective g) c

theorem smulChain_single_empty (g : G) (r : R) :
    smulChain R g (single (∅ : Finset ι) r) = single ∅ r := by
  simp [smulChain, chainMap_single]

theorem supp_smulChain {K : PreAbstractSimplicialComplex ι} (hK : ∀ (g : G), ∀ s ∈ K, g • s ∈ K)
    (g : G) {n : ℕ} {c : Finset ι →₀ R} (hc : supp R (augFaces K) n c) :
    supp R (augFaces K) n (smulChain R g c) := by
  refine supp_chainMap R (MulAction.injective g) (fun s hs => ?_) hc
  rcases hs with rfl | hs
  · exact .inl (image_empty _)
  · exact .inr (hK g s hs)

end Action

/-! ### Construction of equivariant chain maps -/

section Extension

variable [LinearOrder ι] [LinearOrder κ] {R : Type*} [CommRing R]
  {K : PreAbstractSimplicialComplex ι} {L : PreAbstractSimplicialComplex κ}

/-- **Equivariant chain maps into complexes with vanishing homology.** Let `L` be a free
`G`-simplicial complex, and let `K` be a `G`-simplicial complex whose reduced homology vanishes in
the dimensions `-1, …, m - 2`. There are equivariant linear maps `φ n` from the chains of `L` on
faces with `n ≤ m` vertices to such chains of `K` that commute with the boundary maps, including the
augmentation. The map `φ (n + 1)` is obtained from `φ n` with a contraction of the chains of `K`,
for one face of every orbit, and is extended to the other faces by the action. For a combinatorially
connected complex `K` this is related to Proposition 3.6 of arXiv:2612.13068. -/
theorem IsFreeSimplicialGComplex.exists_equivariant_chainMap [Finite G]
    (hL : IsFreeSimplicialGComplex G L) (hK : ∀ (g : G), ∀ s ∈ K, g • s ∈ K) {m : ℕ}
    (hac : IsAcyclicBelow R K m) : ∃ φ : ℕ → (Finset κ →₀ R) →ₗ[R] (Finset ι →₀ R),
      (∀ n ≤ m, ∀ c, supp R (augFaces L) n c → supp R (augFaces K) n (φ n c)) ∧
      (∀ n < m, ∀ c, supp R (augFaces L) (n + 1) c → bd R (φ (n + 1) c) = φ n (bd R c)) ∧
      (∀ n (g : G) c, φ n (smulChain R g c) = smulChain R g (φ n c)) ∧
      φ 0 (single ∅ 1) = single ∅ 1 := by
  classical
  have := Fintype.ofFinite G
  obtain ⟨h, h₁, h₂, -⟩ := exists_contraction augFaces_down (hac _)
  let H := linearCombination R h
  obtain ⟨T, hT⟩ := exists_transversal (G := G) (X := Finset κ) (A := {s | s ∈ L}) hL.smul_ne
  -- the projection onto the faces in the transversal
  let δ : (Finset κ →₀ R) →ₗ[R] (Finset κ →₀ R) :=
    linearCombination R fun s => if s ∈ T then single s 1 else 0
  have hδ : ∀ {n c}, supp R (augFaces L) n c → supp R (augFaces L) n (δ c) := by
    intro n c hc
    change linearCombination R _ c ∈ _
    rw [linearCombination_apply]
    refine Submodule.sum_mem _ fun s hs => Submodule.smul_mem _ _ ?_
    split_ifs
    · exact Finsupp.single_mem_supported R _ (hc hs)
    · exact Submodule.zero_mem _
  have hsum : ∀ {n c}, supp R (augFaces L) (n + 1) c →
      ∑ g : G, smulChain R g (δ (smulChain R g⁻¹ c)) = c := by
    intro n c hc
    have hle : Finsupp.supported R R (faces (augFaces L) (n + 1)) ≤ LinearMap.eqLocus
        (∑ g : G, smulChain R g ∘ₗ δ ∘ₗ smulChain R g⁻¹) LinearMap.id := by
      rw [Finsupp.supported_eq_span_single, Submodule.span_le]
      rintro _ ⟨s, hs, rfl⟩
      rw [faces_augFaces_succ] at hs
      have hterm : ∀ g : G, (smulChain R g ∘ₗ δ ∘ₗ smulChain R g⁻¹) (single s 1) =
          if g⁻¹ • s ∈ T then single s 1 else 0 := by
        intro g
        obtain ⟨ε, -, hε, -⟩ := exists_sign_chainMap R (MulAction.injective g⁻¹) s
        change smulChain R g (δ (chainMap R (g⁻¹ • ·) (single s 1))) = _
        have hδs : δ (chainMap R (g⁻¹ • ·) (single s 1)) =
            if g⁻¹ • s ∈ T then smulChain R g⁻¹ (single s 1) else 0 := by
          rw [hε, map_smul]
          change ε • linearCombination R _ (single (g⁻¹ • s) 1) = _
          rw [linearCombination_single, one_smul]
          split_ifs
          · exact hε.symm
          · rw [smul_zero]
        rw [hδs]
        split_ifs
        · exact smulChain_smulChain_inv g _
        · rw [map_zero]
      obtain ⟨g, hg, huniq⟩ := hT s hs.1
      change (∑ g : G, smulChain R g ∘ₗ δ ∘ₗ smulChain R g⁻¹) (single s 1) = single s 1
      rw [LinearMap.sum_apply, Finset.sum_congr rfl fun g _ => hterm g,
        Finset.sum_eq_single_of_mem g (mem_univ g), ite_eq_left hg]
      exact fun g' _ hg' => ite_eq_right fun h => hg' (huniq g' h)
    have := hle hc
    rwa [LinearMap.mem_eqLocus, LinearMap.sum_apply] at this
  -- the recursion
  obtain ⟨φ, hφ₀, hφ⟩ : ∃ φ : ℕ → (Finset κ →₀ R) →ₗ[R] (Finset ι →₀ R),
      (∀ c, φ 0 c = single ∅ (c ∅)) ∧ ∀ n c, φ (n + 1) c =
        ∑ g : G, smulChain R g (H (φ n (bd R (δ (smulChain R g⁻¹ c))))) :=
    ⟨fun n => Nat.rec (lsingle ∅ ∘ₗ lapply ∅)
      (fun _ ψ => ∑ g : G, smulChain R g ∘ₗ H ∘ₗ ψ ∘ₗ bd R ∘ₗ δ ∘ₗ smulChain R g⁻¹) n,
      fun _ => rfl, fun _ _ => LinearMap.sum_apply _ _ _⟩
  have hsupp : ∀ n ≤ m, ∀ c, supp R (augFaces L) n c → supp R (augFaces K) n (φ n c) := by
    intro n
    induction n with
    | zero =>
      intro _ c _
      rw [hφ₀]
      exact Finsupp.single_mem_supported R _ ⟨empty_mem_augFaces, card_empty⟩
    | succ n ih =>
      intro hn c hc
      rw [hφ]
      exact Submodule.sum_mem _ fun g _ => supp_smulChain hK g (supp_linearCombination h₁ hn
        (ih (by omega) _ (supp_bd R augFaces_down (hδ (supp_smulChain hL.smul_mem _ hc)))))
  have hequiv : ∀ n (g : G) c, φ n (smulChain R g c) = smulChain R g (φ n c) := by
    rintro (_ | n) g c
    · obtain ⟨ε, -, hε, hε'⟩ := exists_sign_chainMap R (MulAction.injective (β := κ) g) ∅
      have h1 : ε = 1 := by
        have := (smulChain_single_empty (ι := κ) g (1 : R)).symm.trans hε
        simpa using (congrArg (fun c => c ∅) this).symm
      rw [hφ₀, hφ₀, smulChain_single_empty]
      have := hε' c
      rw [image_empty, h1, one_mul] at this
      exact congrArg _ this
    · rw [hφ, hφ, map_sum]
      refine Fintype.sum_equiv (Equiv.mulLeft g⁻¹) _ _ fun a => ?_
      rw [← smulChain_mul, ← smulChain_mul, Equiv.coe_mulLeft, mul_inv_cancel_left, mul_inv_rev,
        inv_inv]
  refine ⟨φ, hsupp, ?_, hequiv, by rw [hφ₀, single_eq_same]⟩
  intro n
  induction n with
  | zero =>
    intro hn c hc
    have h0 : ∀ x : Finset κ →₀ R, bd R (φ 0 x) = 0 := fun x => by simp [hφ₀, bd_single, bdFace]
    conv_rhs => rw [← hsum hc, map_sum, map_sum]
    rw [hφ, map_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    have hs := hδ (supp_smulChain hL.smul_mem g⁻¹ hc)
    rw [bd_smulChain, bd_linearCombination_eq h₂ hn
      (hsupp 0 (by omega) _ (supp_bd R augFaces_down hs)), h0, map_zero, sub_zero, bd_smulChain,
      hequiv]
  | succ n ih =>
    intro hn c hc
    conv_rhs => rw [← hsum hc, map_sum, map_sum]
    rw [hφ, map_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    have hs := hδ (supp_smulChain hL.smul_mem g⁻¹ hc)
    have hs' := supp_bd R augFaces_down hs
    rw [bd_smulChain, bd_linearCombination_eq h₂ hn (hsupp _ hn.le _ hs'), ih (by omega) _ hs',
      bd_bd, map_zero, map_zero, sub_zero, bd_smulChain, hequiv]

end Extension

/-! ### Divisibility of the traces -/

/-- **The traces of an equivariant chain map** of a finite free `G`-simplicial complex to itself are
divisible by the order of `G`: the diagonal coefficients are constant on the orbits of the faces,
and each orbit has `|G|` elements. -/
theorem IsFreeSimplicialGComplex.card_dvd_chainTrace [LinearOrder ι] {R : Type*} [CommRing R]
    {K : PreAbstractSimplicialComplex ι} [Finite G] (hK : IsFreeSimplicialGComplex G K)
    (hfin : K.faces.Finite) {n : ℕ} {T : (Finset ι →₀ R) →ₗ[R] (Finset ι →₀ R)}
    (hT : ∀ (g : G) c, supp R K.faces n c → T (smulChain R g c) = smulChain R g (T c)) :
    (Nat.card G : R) ∣ chainTrace K.faces n T := by
  classical
  have := Fintype.ofFinite G
  have hA : (faces K.faces n).Finite := finite_faces hfin n
  obtain ⟨A, hA'⟩ : ∃ A : Finset (Finset ι), A = hA.toFinset := ⟨_, rfl⟩
  have hAmem : ∀ s, s ∈ A ↔ s ∈ K ∧ s.card = n := fun s => by
    rw [hA', hA.mem_toFinset]
    rfl
  have hAsmul : ∀ (g : G), ∀ s ∈ A, g • s ∈ A := fun g s hs => by
    rw [hAmem] at hs ⊢
    exact ⟨hK.smul_mem g s hs.1, by rw [card_smul_finset, hs.2]⟩
  let d : Finset ι → R := fun s => T (single s 1) s
  have hd : ∀ (g : G), ∀ s ∈ A, d (g • s) = d s := by
    intro g s hs
    obtain ⟨ε, hε, hε₁, hε₂⟩ := exists_sign_chainMap R (MulAction.injective g) s
    have h := congrArg (fun c => c (g • s))
      (hT g (single s 1) (Finsupp.single_mem_supported R _ ((hAmem s).1 hs)))
    change T (chainMap R (g • ·) (single s 1)) (s.image (g • ·)) =
      chainMap R (g • ·) (T (single s 1)) (s.image (g • ·)) at h
    rw [hε₁, hε₂, map_smul, Finsupp.smul_apply, smul_eq_mul] at h
    calc d (g • s) = ε * ε * d (g • s) := by rw [hε, one_mul]
      _ = ε * (ε * d s) := by rw [mul_assoc]; exact congrArg _ h
      _ = d s := by rw [← mul_assoc, hε, one_mul]
  obtain ⟨T', hT'⟩ := exists_transversal (G := G) (X := Finset ι) (A := {s | s ∈ K}) hK.smul_ne
  have h₁ : ∀ s ∈ A, d s = ∑ g : G, if g⁻¹ • s ∈ T' then d (g⁻¹ • s) else 0 := by
    intro s hs
    obtain ⟨g, hg, huniq⟩ := hT' s ((hAmem s).1 hs).1
    rw [Finset.sum_eq_single_of_mem g (mem_univ g), ite_eq_left hg, hd _ _ hs]
    exact fun g' _ hg' => ite_eq_right fun h => hg' (huniq g' h)
  refine ⟨∑ s ∈ A, if s ∈ T' then d s else 0, ?_⟩
  rw [chainTrace, finsum_mem_eq_finite_toFinset_sum _ hA, ← hA', Finset.sum_congr rfl h₁,
    Finset.sum_comm, Nat.card_eq_fintype_card, ← nsmul_eq_mul, ← Finset.card_univ,
    ← Finset.sum_const]
  refine Finset.sum_congr rfl fun g _ => ?_
  exact Finset.sum_bij' (fun s _ => g⁻¹ • s) (fun s _ => g • s) (fun s hs => hAsmul _ s hs)
    (fun s hs => hAsmul _ s hs) (fun s _ => smul_inv_smul g s) (fun s _ => inv_smul_smul g s)
    fun s _ => rfl

end TopComb
