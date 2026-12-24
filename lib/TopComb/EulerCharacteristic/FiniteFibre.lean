module

public import TopComb.EulerCharacteristic.FiniteCover
public import TopComb.Cech.Acyclic

@[expose] public section

/-!
# Euler characteristics of fibrations with finite fibre associated to a group action

Let a group `N` act on a compact Hausdorff space `V` and on a finite discrete space `E`, and let
`V₀ ⊆ V` be closed and invariant. If a normal subgroup `N₀` of finite index acts trivially on `E`
and contains the isotropy groups of the points of `V − V₀`, then `(V × E)/N → V/N` is a covering
outside `V₀/N` with fibre `E`, and

`χ((V × E)/N, (V₀ × E)/N) = |E| χ(V/N, V₀/N)`

when the pairs involved are of finite type (`Cech.eulerChar_orbit_prod_finite`): the group `N/N₀`
acts freely on `V/N₀` and `(V × E)/N₀ = V/N₀ × E` outside the subspaces.

* `Cech.eulerChar_prod_finite`: `χ(Q × E, Q₀ × E) = |E| χ(Q, Q₀)`.
-/

noncomputable section

open Set Topology CategoryTheory MulAction
open scoped Pointwise

universe u v

namespace TopComb.Cech

section Product

variable {Q E : Type u} [TopologicalSpace Q] [CompactSpace Q] [T2Space Q] [TopologicalSpace E]
  [T2Space E] [Finite E]

/-- **Products with a finite discrete space**: `(Q × E, Q₀ × E)` is of finite type if `(Q, Q₀)` is,
and `χ(Q × E, Q₀ × E) = |E| χ(Q, Q₀)`. -/
theorem eulerChar_prod_finite {Q₀ : Set Q} (hQ₀ : IsClosed Q₀)
    (h : CohomologyFG Q Q₀ intCoeff.{u}) :
    CohomologyFG (Q × E) (Prod.fst ⁻¹' Q₀) intCoeff.{u} ∧
      eulerChar (Q × E) (Prod.fst ⁻¹' Q₀) = Nat.card E * eulerChar Q Q₀ := by
  classical
  have := Fintype.ofFinite E
  let A : Finset E → Set (Q × E) := fun s => {x | x.2 ∈ s → x.1 ∈ Q₀}
  have hAc : ∀ s, IsClosed (A s) := fun s => by
    have : A s = Prod.snd ⁻¹' (sᶜ : Set E) ∪ Prod.fst ⁻¹' Q₀ := by
      ext x
      simp only [A, mem_ofPred_eq, mem_union, mem_preimage, mem_compl_iff, Finset.mem_coe]
      tauto
    rw [this]
    exact ((Set.toFinite _).isClosed.preimage continuous_snd).union (hQ₀.preimage continuous_fst)
  have key : ∀ s : Finset E, CohomologyFG (Q × E) (A s) intCoeff.{u} ∧
      eulerChar (Q × E) (A s) = s.card * eulerChar Q Q₀ := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      rw [show A ∅ = univ from eq_univ_of_forall fun x hx => absurd hx (Finset.notMem_empty _)]
      exact ⟨cohomologyFG_univ _, by simp⟩
    | insert a s ha ih =>
      have hsub : A (insert a s) ⊆ A s := fun x hx hs => hx (Finset.mem_insert_of_mem hs)
      have : CompactSpace ↥(A s) := isCompact_iff_compactSpace.1 (hAc s).isCompact
      let g : Q → ↥(A s) := fun q => ⟨(q, a), fun h => absurd h ha⟩
      have hg : Continuous g := (continuous_id.prodMk continuous_const).subtype_mk _
      have hpre : g ⁻¹' (Subtype.val ⁻¹' A (insert a s)) = Q₀ := by
        ext q
        exact ⟨fun hq => hq (Finset.mem_insert_self a s), fun hq _ => hq⟩
      have hB : IsClosed (Subtype.val ⁻¹' A (insert a s) : Set ↥(A s)) :=
        (hAc _).preimage continuous_subtype_val
      have hcov : range g ∪ (Subtype.val ⁻¹' A (insert a s) : Set ↥(A s)) = univ := by
        refine eq_univ_of_forall fun ⟨⟨q, e⟩, hx⟩ => ?_
        by_cases he : e = a
        · subst he
          exact Or.inl ⟨q, rfl⟩
        · exact Or.inr fun he' => hx ((Finset.mem_insert.1 he').resolve_left he)
      have hinj : InjOn g (g ⁻¹' (Subtype.val ⁻¹' A (insert a s)))ᶜ := fun q _ q' _ hq =>
        congrArg (fun z : ↥(A s) => z.1.1) hq
      have h₁ := (cohomologyFG_iff_of_relHomeomorph hg hB hcov hinj).1 (hpre.symm ▸ h)
      have h₂ := eulerChar_eq_of_relHomeomorph hg hB hcov hinj
      rw [hpre] at h₂
      refine ⟨cohomologyFG_triple_middle (hAc s) hsub ih.1 h₁, ?_⟩
      rw [eulerChar_triple (hAc s) hsub ih.1 h₁, ih.2, ← h₂, Finset.card_insert_of_notMem ha]
      push_cast
      ring
  have huniv : A Finset.univ = Prod.fst ⁻¹' Q₀ := by
    ext x
    exact ⟨fun hx => hx (Finset.mem_univ _), fun hx _ => hx⟩
  have h' := key Finset.univ
  rw [huniv, Finset.card_univ, Fintype.card_eq_nat_card] at h'
  exact h'

end Product

section Group

variable {N : Type v} [Group N] {V E : Type u} [TopologicalSpace V] [CompactSpace V] [T2Space V]
  [MulAction N V] [ContinuousConstSMul N V]

omit [T2Space V] in
/-- **Finite free quotients in two steps**: let `N` act on `V` with a normal subgroup `N₀` of
finite index containing the isotropy groups of the points outside the closed invariant set `V₀`.
If `V/N₀` is Hausdorff and the pairs are of finite type, then
`χ(V/N₀, V₀/N₀) = |N/N₀| χ(V/N, V₀/N)`. -/
theorem eulerChar_quotient_normal (N₀ : Subgroup N) [N₀.Normal] [Finite (N ⧸ N₀)]
    [T2Space (orbitRel.Quotient N₀ V)] {V₀ : Set V} (hV₀ : IsClosed V₀)
    (hinv : ∀ n : N, n • V₀ ⊆ V₀) (hst : ∀ v ∉ V₀, stabilizer N v ≤ N₀)
    (h₁ : CohomologyFG (orbitRel.Quotient N₀ V) (Quotient.mk (orbitRel N₀ V) '' V₀) intCoeff.{u})
    (h₂ : CohomologyFG (orbitRel.Quotient N V) (Quotient.mk (orbitRel N V) '' V₀) intCoeff.{u}) :
    eulerChar (orbitRel.Quotient N₀ V) (Quotient.mk (orbitRel N₀ V) '' V₀) =
      Nat.card (N ⧸ N₀) *
        eulerChar (orbitRel.Quotient N V) (Quotient.mk (orbitRel N V) '' V₀) := by
  have hc : IsClosed (Quotient.mk (orbitRel N₀ V) '' V₀) := isClosed_image_mk hV₀ fun n => hinv n
  have hi := smul_image_mk_subset N₀ hinv
  have he : quotientQuotientHomeomorph V N₀ ⁻¹' (Quotient.mk (orbitRel N V) '' V₀) =
      Quotient.mk (orbitRel (N ⧸ N₀) (orbitRel.Quotient N₀ V)) ''
        (Quotient.mk (orbitRel N₀ V) '' V₀) := by
    ext q
    induction q using Quotient.inductionOn with | h ξ => ?_
    induction ξ using Quotient.inductionOn with | h v => ?_
    refine (mk_mem_image_mk_iff hinv).trans ?_
    refine (mk_mem_image_mk_iff (G := N₀) fun g => hinv g).symm.trans ?_
    exact (mk_mem_image_mk_iff hi).symm
  rw [← eulerChar_eq_of_homeomorph _ he]
  refine eulerChar_eq_card_mul (N ⧸ N₀) hc hi (fun a ha ξ hξ haξ => ha ?_) h₁
    ((cohomologyFG_iff_of_homeomorph _ he).2 h₂)
  induction a using QuotientGroup.induction_on with | H n => ?_
  induction ξ using Quotient.inductionOn with | h v => ?_
  obtain ⟨m, hm⟩ : ∃ m : N₀, m • v = n • v := Quotient.exact haξ
  have hv : v ∉ V₀ := fun hv => hξ ⟨v, hv, rfl⟩
  have hmn : (m : N)⁻¹ * n ∈ N₀ := hst v hv (mem_stabilizer_iff.2 (by
    rw [mul_smul, inv_smul_eq_iff]
    exact hm.symm))
  refine (QuotientGroup.eq_one_iff n).2 ?_
  simpa using N₀.mul_mem m.2 hmn

/-- **The orbit space of a product with a space on which the group acts trivially**:
`(V × E)/N ≃ₜ V/N × E`. -/
def orbitProdHomeomorphOfTrivial {N : Type*} [Group N] {V : Type*} [TopologicalSpace V]
    [MulAction N V] [ContinuousConstSMul N V] {E : Type*} [TopologicalSpace E] [MulAction N E]
    (htriv : ∀ (n : N) (e : E), n • e = e) :
    orbitRel.Quotient N (V × E) ≃ₜ orbitRel.Quotient N V × E where
  toFun := Quotient.lift (fun x => (Quotient.mk (orbitRel N V) x.1, x.2)) fun a b hab => by
    obtain ⟨n, rfl⟩ := hab
    exact Prod.ext (Quotient.sound ⟨n, rfl⟩) (htriv n b.2)
  invFun x := Quotient.liftOn x.1 (fun v => Quotient.mk (orbitRel N (V × E)) (v, x.2))
    fun a b hab => by
      obtain ⟨n, rfl⟩ := hab
      exact Quotient.sound ⟨n, Prod.ext rfl (htriv n x.2)⟩
  left_inv q := by
    induction q using Quotient.inductionOn with | h x => rfl
  right_inv := by
    rintro ⟨q, e⟩
    induction q using Quotient.inductionOn with | h x => rfl
  continuous_toFun :=
    ((continuous_quotient_mk'.comp continuous_fst).prodMk continuous_snd).quotient_lift _
  continuous_invFun := by
    have hq : IsOpenQuotientMap (Prod.map (Quotient.mk (orbitRel N V)) (id : E → E)) :=
      (isOpenQuotientMap_quotientMk (Γ := N) (T := V)).prodMap IsOpenQuotientMap.id
    exact hq.isQuotientMap.continuous_iff.2 continuous_quotient_mk'

variable [TopologicalSpace E] [T2Space E] [Finite E] [MulAction N E] [ContinuousConstSMul N E]

omit [T2Space V] in
/-- **Multiplicativity for finite fibres**: let `N` act on the compact Hausdorff space `V` and on
the finite discrete space `E`, and let the normal subgroup `N₀` of finite index act trivially on
`E` and contain the isotropy groups of the points outside the closed invariant set `V₀ ⊆ V`. Then
`χ((V × E)/N, (V₀ × E)/N) = |E| χ(V/N, V₀/N)`, when the pairs `(V/N₀, V₀/N₀)`, `(V/N, V₀/N)` and
`((V × E)/N, (V₀ × E)/N)` are of finite type. -/
theorem eulerChar_orbit_prod_finite (N₀ : Subgroup N) [N₀.Normal] [Finite (N ⧸ N₀)]
    [T2Space (orbitRel.Quotient N₀ V)] (htriv : ∀ n ∈ N₀, ∀ e : E, n • e = e) {V₀ : Set V}
    (hV₀ : IsClosed V₀) (hinv : ∀ n : N, n • V₀ ⊆ V₀) (hst : ∀ v ∉ V₀, stabilizer N v ≤ N₀)
    (h₁ : CohomologyFG (orbitRel.Quotient N₀ V) (Quotient.mk (orbitRel N₀ V) '' V₀) intCoeff.{u})
    (h₂ : CohomologyFG (orbitRel.Quotient N V) (Quotient.mk (orbitRel N V) '' V₀) intCoeff.{u})
    (h₃ : CohomologyFG (orbitRel.Quotient N (V × E))
      (Quotient.mk (orbitRel N (V × E)) '' (Prod.fst ⁻¹' V₀)) intCoeff.{u}) :
    eulerChar (orbitRel.Quotient N (V × E))
        (Quotient.mk (orbitRel N (V × E)) '' (Prod.fst ⁻¹' V₀)) =
      Nat.card E * eulerChar (orbitRel.Quotient N V) (Quotient.mk (orbitRel N V) '' V₀) := by
  let e := orbitProdHomeomorphOfTrivial (N := N₀) (V := V) (E := E)
    fun n e => htriv n n.2 e
  have hinv' : ∀ n : N, n • (Prod.fst ⁻¹' V₀ : Set (V × E)) ⊆ Prod.fst ⁻¹' V₀ := by
    rintro n _ ⟨x, hx, rfl⟩
    exact hinv n ⟨x.1, hx, rfl⟩
  have he : e ⁻¹' (Prod.fst ⁻¹' (Quotient.mk (orbitRel N₀ V) '' V₀)) =
      Quotient.mk (orbitRel N₀ (V × E)) '' (Prod.fst ⁻¹' V₀) := by
    ext q
    induction q using Quotient.inductionOn with | h x => ?_
    exact (mk_mem_image_mk_iff (G := N₀) (x := x.1) fun g => hinv g).trans
      (mk_mem_image_mk_iff (G := N₀) (x := x) fun g => hinv' g).symm
  have : T2Space (orbitRel.Quotient N₀ (V × E)) := e.symm.t2Space
  obtain ⟨h₄, h₅⟩ := eulerChar_prod_finite (E := E)
    (isClosed_image_mk (G := N₀) hV₀ fun n => hinv n) h₁
  have h₆ := eulerChar_quotient_normal (V := V × E) N₀ (hV₀.preimage continuous_fst) hinv'
    (fun v hv n hn => hst v.1 hv (congrArg Prod.fst hn))
    ((cohomologyFG_iff_of_homeomorph e he).2 h₄) h₃
  rw [eulerChar_eq_of_homeomorph e he, h₅, eulerChar_quotient_normal N₀ hV₀ hinv hst h₁ h₂] at h₆
  refine mul_left_cancel₀ (a := (Nat.card (N ⧸ N₀) : ℤ)) (by exact_mod_cast Nat.card_pos.ne') ?_
  rw [← h₆]
  ring

end Group

end TopComb.Cech
