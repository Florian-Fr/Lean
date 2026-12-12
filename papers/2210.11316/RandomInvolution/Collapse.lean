module

public import RandomInvolution.Defs
public import TauCeti.AlgebraicTopology.SimplicialComplex.Collapse.Basic
public import Mathlib.Data.Finset.Grade

@[expose] public section

/-!
# Lifting an elementary collapse to the separated deleted join

Lemma 27 of arXiv:2210.11316, for a complex `X` on `V` (TauCeti's
`PreAbstractSimplicialComplex`, nonempty faces) with the separation taken in a graph `G`.

* `sepJoinCx G X`: the separated deleted join `X^{*2}_{Δ̄}`, separated with respect to `G`.
* `sigmaF G X f`: `Σ_f`, the faces `σ` of `X`, together with `∅`, such that `f * σ` is a face of
  `X^{*2}_{Δ̄}`.
* `lemma_27`: if `(f, f ∪ {v})` is a free pair of `X` and `Σ_f = Σ_{f ∪ {v}}`, then
  `X^{*2}_{Δ̄}` collapses to `(X ∖ {f, f ∪ {v}})^{*2}_{Δ̄}`. The pairs
  `(f * σ, (f ∪ {v}) * σ)` and `(σ * f, σ * (f ∪ {v}))`, `σ ∈ Σ_f`, are removed in order of
  decreasing `|σ|` (`collapsesTo_deleteAll`).
* `lemma_27_example`: for the path `0 – 1 – 2` and its clique complex `X`, `({0}, {0, 1})` is a
  free pair of `X`, but `X^{*2}_{Δ̄}` (a hexagon, which has no free pair) does not collapse to
  `(X ∖ {{0}, {0, 1}})^{*2}_{Δ̄}`. Here `Σ_{{0}} = {∅, {2}}` and `Σ_{{0, 1}} = {∅}`.
-/

noncomputable section
open Finset PreAbstractSimplicialComplex TopComb

namespace RandomInvolution

section DeleteAll

variable {ι : Type*}

/-- The faces of `K` that contain no member of `S`. -/
def deleteAll (K : PreAbstractSimplicialComplex ι) (S : Set (Finset ι)) :
    PreAbstractSimplicialComplex ι where
  faces := {ω | ω ∈ K ∧ ∀ s ∈ S, ¬ s ⊆ ω}
  isRelLowerSet_faces := by
    rintro a ⟨haK, haS⟩
    exact ⟨(K.isRelLowerSet_faces haK).1, fun b hba hbne =>
      ⟨(K.isRelLowerSet_faces haK).2 hba hbne, fun s hs hsb => haS s hs (hsb.trans hba)⟩⟩

theorem mem_deleteAll {K : PreAbstractSimplicialComplex ι} {S : Set (Finset ι)}
    {ω : Finset ι} : ω ∈ deleteAll K S ↔ ω ∈ K ∧ ∀ s ∈ S, ¬ s ⊆ ω :=
  Iff.rfl

/-- A family of pairs `(lo a, up a)`, `a ∈ T`, can be collapsed away in order of decreasing rank
`r a` if each `lo a` lies only in `lo a`, `up a` and faces containing some `lo b` of larger
rank. -/
theorem collapsesTo_deleteAll {α : Type*} [DecidableEq α] (K : PreAbstractSimplicialComplex ι)
    (T : Finset α) (lo up : α → Finset ι) (r : α → ℕ)
    (hlo : ∀ a ∈ T, lo a ∈ K) (hup : ∀ a ∈ T, up a ∈ K) (hss : ∀ a ∈ T, lo a ⊂ up a)
    (hsub : ∀ a ∈ T, ∀ b ∈ T, lo b ⊆ up a → b = a ∨ r b < r a)
    (hfree : ∀ a ∈ T, ∀ ω ∈ K, lo a ⊆ ω → ω = lo a ∨ ω = up a ∨ ∃ b ∈ T, r a < r b ∧ lo b ⊆ ω) :
    K.CollapsesTo (deleteAll K (lo '' T)) := by
  -- `D` is the set of pairs already removed; it is closed upwards in rank
  suffices H : ∀ n, ∀ D ⊆ T, (∀ b ∈ D, ∀ c ∈ T, r b < r c → c ∈ D) → #(T \ D) = n →
      (deleteAll K (lo '' D)).CollapsesTo (deleteAll K (lo '' T)) by
    have he : deleteAll K ∅ = K :=
      SetLike.ext fun ω => by simp [mem_deleteAll]
    simpa [he] using H _ ∅ (empty_subset _) (by simp) rfl
  intro n
  induction n with
  | zero =>
    intro D hD _ hn
    obtain rfl : D = T := Subset.antisymm hD (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hn))
    exact CollapsesTo.refl _
  | succ n ih =>
    intro D hD hcl hn
    obtain ⟨a, ha, hmax⟩ := exists_max_image (T \ D) r (card_pos.mp (by omega))
    obtain ⟨haT, haD⟩ := mem_sdiff.mp ha
    have hnot (b : α) (hb : b ∈ D) (h : lo b ⊆ up a) : False := by
      rcases hsub a haT b (hD hb) h with rfl | h'
      · exact haD hb
      · exact haD (hcl b hb a haT h')
    have hpair : IsFreePair (deleteAll K (lo '' D)) (lo a) (up a) := by
      refine ⟨⟨hlo a haT, ?_⟩, ⟨hup a haT, ?_⟩, hss a haT, ?_⟩
      · rintro _ ⟨b, hb, rfl⟩ h
        exact hnot b hb (h.trans (hss a haT).subset)
      · rintro _ ⟨b, hb, rfl⟩ h
        exact hnot b hb h
      · intro ω hω haω
        rcases hfree a haT ω hω.1 haω with h | h | ⟨b, hbT, hab, hbω⟩
        · exact Or.inl h
        · exact Or.inr h
        · by_cases hbD : b ∈ D
          · exact (hω.2 _ ⟨b, hbD, rfl⟩ hbω).elim
          · exact ((hmax b (mem_sdiff.mpr ⟨hbT, hbD⟩)).not_gt hab).elim
    have hdel : deletion (deleteAll K (lo '' D)) (lo a) =
        deleteAll K (lo '' ((insert a D : Finset α) : Set α)) := by
      refine SetLike.ext fun ω => ?_
      simp only [mem_deletion, mem_deleteAll, coe_insert, Set.image_insert_eq,
        Set.mem_insert_iff, forall_eq_or_imp]
      tauto
    refine CollapsesTo.head (ElementaryCollapsesTo.of_isFreePair hpair hdel.symm) (ih (insert a D)
      (insert_subset haT hD) ?_ ?_)
    · intro b hb c hc hbc
      rcases mem_insert.mp hb with rfl | hb
      · by_contra hcD
        have hcD' : c ∉ D := fun h => hcD (mem_insert_of_mem h)
        exact (hmax c (mem_sdiff.mpr ⟨hc, hcD'⟩)).not_gt hbc
      · exact mem_insert_of_mem (hcl b hb c hc hbc)
    · rw [sdiff_insert, card_erase_of_mem ha]
      omega

end DeleteAll

variable {V : Type} (G : SimpleGraph V)

theorem sep_mono {A B A' B' : Finset V} (h : Sep G A B) (hA : A' ⊆ A) (hB : B' ⊆ B) :
    Sep G A' B' :=
  ⟨h.1.mono hA hB, fun a ha b hb => h.2 a (hA ha) b (hB hb)⟩

theorem sep_comm {A B : Finset V} : Sep G A B ↔ Sep G B A :=
  ⟨fun h => ⟨h.1.symm, fun a ha b hb hab => h.2 b hb a ha (G.adj_symm hab)⟩,
    fun h => ⟨h.1.symm, fun a ha b hb hab => h.2 b hb a ha (G.adj_symm hab)⟩⟩

theorem empty_or_mem_mono {X : PreAbstractSimplicialComplex V} {A B : Finset V}
    (h : A = ∅ ∨ A ∈ X) (hBA : B ⊆ A) : B = ∅ ∨ B ∈ X := by
  rcases B.eq_empty_or_nonempty with hB | hB
  · exact Or.inl hB
  · rcases h with rfl | hA
    · exact Or.inl (subset_empty.mp hBA)
    · exact Or.inr ((X.isRelLowerSet_faces hA).2 hBA hB)

/-- The separated deleted join `X^{*2}_{Δ̄}` of a complex `X` on `V`, separated with respect to
`G`. -/
def sepJoinCx (X : PreAbstractSimplicialComplex V) :
    PreAbstractSimplicialComplex (Signed.Label V) where
  faces := {ω | ω.Nonempty ∧ ω ∈ sepJoin G {σ | σ = ∅ ∨ σ ∈ X}}
  isRelLowerSet_faces := by
    rintro a ⟨hne, hl, hr, hs⟩
    exact ⟨hne, fun b hba hbne => ⟨hbne, empty_or_mem_mono hl (toLeft_subset_toLeft hba),
      empty_or_mem_mono hr (toRight_subset_toRight hba),
      sep_mono G hs (toLeft_subset_toLeft hba) (toRight_subset_toRight hba)⟩⟩

/-- `Σ_f(X)`: the faces `σ` of `X`, together with `∅`, such that `f * σ` is a face of the
separated deleted join (for `f ∈ X`): `σ` is disjoint from `f` and no vertex of `σ` is adjacent
in `G` to a vertex of `f`. -/
def sigmaF (X : PreAbstractSimplicialComplex V) (f : Finset V) : Set (Finset V) :=
  {σ | (σ = ∅ ∨ σ ∈ X) ∧ Sep G f σ}

section Sides

/-- The side `b` of a vertex set of `V ⊕ V`: the plus side for `b = true`, the minus side for
`b = false`. -/
def part (b : Bool) (ω : Finset (Signed.Label V)) : Finset V :=
  if b then ω.toLeft else ω.toRight

/-- `A` on side `b` and `B` on the other side. -/
def sj (b : Bool) (A B : Finset V) : Finset (Signed.Label V) :=
  if b then A.disjSum B else B.disjSum A


theorem part_sj (b b' : Bool) (A B : Finset V) :
    part b' (sj b A B) = if b' = b then A else B := by
  cases b <;> cases b' <;> simp [part, sj]

theorem sj_part (b : Bool) (ω : Finset (Signed.Label V)) : sj b (part b ω) (part (!b) ω) = ω := by
  cases b <;> simp [part, sj, toLeft_disjSum_toRight]

theorem sj_subset_iff {b : Bool} {A B : Finset V} {ω : Finset (Signed.Label V)} :
    sj b A B ⊆ ω ↔ A ⊆ part b ω ∧ B ⊆ part (!b) ω := by
  cases b <;> simp [part, sj, disjSum_subset, and_comm]

theorem mem_sepJoinCx_iff (b : Bool) {X : PreAbstractSimplicialComplex V}
    {ω : Finset (Signed.Label V)} : ω ∈ sepJoinCx G X ↔ ω.Nonempty ∧
      (part b ω = ∅ ∨ part b ω ∈ X) ∧ (part (!b) ω = ∅ ∨ part (!b) ω ∈ X) ∧
      Sep G (part b ω) (part (!b) ω) := by
  cases b
  · change ω.Nonempty ∧ _ ∧ _ ∧ Sep G ω.toLeft ω.toRight ↔ _
    simp only [part, Bool.not_false, Bool.false_eq_true, ite_false, ite_true]
    rw [sep_comm]
    tauto
  · exact Iff.rfl

theorem sj_nonempty {b : Bool} {A B : Finset V} (hA : A.Nonempty) : (sj b A B).Nonempty := by
  obtain ⟨a, ha⟩ := hA
  cases b
  · exact ⟨.inr a, by simpa [sj] using ha⟩
  · exact ⟨.inl a, by simpa [sj] using ha⟩

theorem sj_mem {b : Bool} {X : PreAbstractSimplicialComplex V} {A B : Finset V} (hA : A ∈ X)
    (hB : B = ∅ ∨ B ∈ X) (hs : Sep G A B) : sj b A B ∈ sepJoinCx G X := by
  rw [mem_sepJoinCx_iff G b, part_sj, part_sj]
  simp only [ite_true, Bool.not_ne_self, ite_false]
  exact ⟨sj_nonempty (X.isRelLowerSet_faces hA).1, Or.inr hA, hB, hs⟩

end Sides

theorem mem_sepJoinCx_deletion {X : PreAbstractSimplicialComplex V} {f : Finset V}
    (hf : f.Nonempty) {ω : Finset (Signed.Label V)} :
    ω ∈ sepJoinCx G (deletion X f) ↔ ω ∈ sepJoinCx G X ∧ ∀ b, ¬ f ⊆ part b ω := by
  rw [Bool.forall_bool, mem_sepJoinCx_iff G true, mem_sepJoinCx_iff G true]
  simp only [Bool.not_true, mem_deletion]
  have he (A : Finset V) : (A = ∅ ∨ A ∈ X ∧ ¬ f ⊆ A) ↔ (A = ∅ ∨ A ∈ X) ∧ ¬ f ⊆ A := by
    constructor
    · rintro (rfl | h)
      · exact ⟨Or.inl rfl, fun h => hf.ne_empty (subset_empty.mp h)⟩
      · exact ⟨Or.inr h.1, h.2⟩
    · rintro ⟨rfl | h, h'⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨h, h'⟩
  rw [he, he]
  tauto

/-- **Lemma 27 of arXiv:2210.11316**, with the hypothesis `Σ_f = Σ_{f ∪ {v}}` and the
separation taken in `G`: if `(f, f ∪ {v})` is a free pair of `X`, then `X^{*2}_{Δ̄}` collapses to
`(X ∖ {f, f ∪ {v}})^{*2}_{Δ̄}`. -/
theorem lemma_27 [Fintype V] [DecidableEq V] {X : PreAbstractSimplicialComplex V}
    {f : Finset V} {v : V}
    (hfree : X.IsFreePair f (insert v f)) (hsig : sigmaF G X f = sigmaF G X (insert v f)) :
    (sepJoinCx G X).CollapsesTo (sepJoinCx G (deletion X f)) := by
  classical
  have hf : f.Nonempty := (X.isRelLowerSet_faces hfree.lower_mem).1
  have hvf : v ∉ f := fun h => hfree.lower_ssubset_upper.ne (insert_eq_of_mem h).symm
  let T : Finset (Finset V × Bool) := (univ.filter (· ∈ sigmaF G X f)) ×ˢ univ
  have hT {σ : Finset V} {b : Bool} : (σ, b) ∈ T ↔ σ ∈ sigmaF G X f := by simp [T]
  let lo : Finset V × Bool → Finset (Signed.Label V) := fun a => sj a.2 f a.1
  let up : Finset V × Bool → Finset (Signed.Label V) := fun a => sj a.2 (insert v f) a.1
  have hsj {b b' : Bool} {A B A' B' : Finset V} :
      sj b' A' B' ⊆ sj b A B ↔ if b' = b then A' ⊆ A ∧ B' ⊆ B else A' ⊆ B ∧ B' ⊆ A := by
    rw [sj_subset_iff, part_sj, part_sj]
    cases b <;> cases b' <;> simp
  have hcoll := collapsesTo_deleteAll (sepJoinCx G X) T lo up (fun a => #a.1)
    (fun ⟨σ, b⟩ h => sj_mem G hfree.lower_mem (hT.mp h).1 (hT.mp h).2)
    (fun ⟨σ, b⟩ h => by
      have h' : σ ∈ sigmaF G X (insert v f) := hsig ▸ hT.mp h
      exact sj_mem G hfree.upper_mem h'.1 h'.2)
    (fun ⟨σ, b⟩ _ => by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨hsj.mpr (by simp [subset_insert]), fun h => hvf ?_⟩
      have := congrArg (part b) h
      simp only [lo, up, part_sj, ite_true] at this
      exact this ▸ mem_insert_self v f)
    (fun ⟨σ, b⟩ hσ ⟨σ', b'⟩ hσ' h => by
      simp only [lo, up] at h
      rw [hsj] at h
      by_cases hb : b' = b
      · subst hb
        simp only [ite_true] at h
        rcases h.2.eq_or_ssubset with rfl | hlt
        · exact Or.inl rfl
        · exact Or.inr (card_lt_card hlt)
      · simp only [hb, ite_false] at h
        exact (Finset.disjoint_left.mp (hT.mp hσ).2.1 (hf.choose_spec)
          (h.1 hf.choose_spec)).elim)
    (fun ⟨σ, b⟩ hσ ω hω h => by
      simp only [lo, up] at h ⊢
      rw [sj_subset_iff] at h
      rw [mem_sepJoinCx_iff G b] at hω
      obtain ⟨-, hA, hB, hs⟩ := hω
      have hAX : part b ω ∈ X := hA.resolve_left fun h' => hf.ne_empty (subset_empty.mp (h' ▸ h.1))
      have hB' : part (!b) ω ∈ sigmaF G X f := ⟨hB, sep_mono G hs h.1 subset_rfl⟩
      rcases h.2.eq_or_ssubset with hσB | hlt
      · rcases hfree.eq_lower_or_eq_upper hAX h.1 with hA' | hA'
        · exact Or.inl (by rw [← sj_part b ω, hA', hσB])
        · exact Or.inr (Or.inl (by rw [← sj_part b ω, hA', hσB]))
      · refine Or.inr (Or.inr ⟨(part (!b) ω, b), hT.mpr hB', card_lt_card hlt, ?_⟩)
        exact sj_subset_iff.mpr ⟨h.1, subset_rfl⟩)
  convert hcoll using 1
  refine SetLike.ext fun ω => ?_
  rw [mem_sepJoinCx_deletion G hf, mem_deleteAll]
  constructor
  · rintro ⟨hω, hb⟩
    refine ⟨hω, ?_⟩
    rintro _ ⟨⟨σ, b⟩, -, rfl⟩ h
    exact hb b (sj_subset_iff.mp h).1
  · rintro ⟨hω, hb⟩
    refine ⟨hω, fun b hfb => ?_⟩
    obtain ⟨-, -, hB, hs⟩ := (mem_sepJoinCx_iff G b).mp hω
    refine hb _ ⟨(part (!b) ω, b), hT.mpr ⟨hB, sep_mono G hs hfb subset_rfl⟩, rfl⟩ ?_
    exact sj_subset_iff.mpr ⟨hfb, subset_rfl⟩

section Example

/-- The path `0 – 1 – 2`. -/
def path3 : SimpleGraph (Fin 3) where
  Adj a b := a.val + 1 = b.val ∨ b.val + 1 = a.val
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => by rcases h with h | h <;> omega⟩

instance : DecidableRel path3.Adj := fun a b =>
  inferInstanceAs (Decidable (a.val + 1 = b.val ∨ b.val + 1 = a.val))

/-- The faces of the clique complex of `path3`. -/
def path3Faces : Finset (Finset (Fin 3)) := {{0}, {1}, {2}, {0, 1}, {1, 2}}

/-- The clique complex of the path `0 – 1 – 2`. -/
def path3Cx : PreAbstractSimplicialComplex (Fin 3) where
  faces := {s | s ∈ path3Faces}
  isRelLowerSet_faces := by
    have h : ∀ a ∈ path3Faces, a.Nonempty ∧ ∀ b ∈ a.powerset, b.Nonempty → b ∈ path3Faces := by
      decide
    intro a ha
    exact ⟨(h a ha).1, fun b hba hb => (h a ha).2 b (mem_powerset.mpr hba) hb⟩

theorem mem_path3Cx_iff (s : Finset (Fin 3)) :
    s ∈ path3Cx ↔ s.Nonempty ∧ path3.IsClique (s : Set (Fin 3)) := by
  have h : ∀ s : Finset (Fin 3), s ∈ path3Faces ↔
      s.Nonempty ∧ ∀ a ∈ s, ∀ b ∈ s, a ≠ b → path3.Adj a b := by
    decide
  rw [SimpleGraph.isClique_iff, Set.Pairwise]
  exact (h s).trans (by simp)

/-- Membership in the separated deleted join of `path3Cx`, in decidable form. -/
theorem mem_sepJoinCx_path3 (ω : Finset (Signed.Label (Fin 3))) :
    ω ∈ sepJoinCx path3 path3Cx ↔ ω.Nonempty ∧
      (ω.toLeft = ∅ ∨ ω.toLeft ∈ path3Faces) ∧ (ω.toRight = ∅ ∨ ω.toRight ∈ path3Faces) ∧
      Disjoint ω.toLeft ω.toRight ∧ ∀ a ∈ ω.toLeft, ∀ b ∈ ω.toRight, ¬ path3.Adj a b :=
  Iff.rfl

/-- The separated deleted join of `path3Cx` is a hexagon: its faces have at most two vertices,
and every vertex lies in two distinct edges. So it has no free pair. -/
theorem not_isFreePair_sepJoinCx_path3 (σ τ : Finset (Signed.Label (Fin 3))) :
    ¬ (sepJoinCx path3 path3Cx).IsFreePair σ τ := by
  intro h
  have hcard : ∀ A ∈ insert ∅ path3Faces, ∀ B ∈ insert ∅ path3Faces,
      Disjoint A B → (∀ a ∈ A, ∀ b ∈ B, ¬ path3.Adj a b) → #A + #B ≤ 2 := by
    decide
  have hle (ω : Finset (Signed.Label (Fin 3))) (hω : ω ∈ sepJoinCx path3 path3Cx) : #ω ≤ 2 := by
    obtain ⟨-, h₁, h₂, h₃, h₄⟩ := (mem_sepJoinCx_path3 ω).mp hω
    rw [← card_toLeft_add_card_toRight]
    exact hcard _ (mem_insert.mpr h₁) _ (mem_insert.mpr h₂) h₃ h₄
  let e₁ : Signed.Label (Fin 3) → Finset (Signed.Label (Fin 3))
    | .inl 0 => {.inl 0, .inl 1} | .inl 1 => {.inl 0, .inl 1} | .inl 2 => {.inl 1, .inl 2}
    | .inr 0 => {.inr 0, .inr 1} | .inr 1 => {.inr 0, .inr 1} | .inr 2 => {.inr 1, .inr 2}
  let e₂ : Signed.Label (Fin 3) → Finset (Signed.Label (Fin 3))
    | .inl 0 => {.inl 0, .inr 2} | .inl 1 => {.inl 1, .inl 2} | .inl 2 => {.inl 2, .inr 0}
    | .inr 0 => {.inl 2, .inr 0} | .inr 1 => {.inr 1, .inr 2} | .inr 2 => {.inl 0, .inr 2}
  have hedge : ∀ x, e₁ x ≠ e₂ x ∧ x ∈ e₁ x ∧ x ∈ e₂ x ∧ #(e₁ x) = 2 ∧ #(e₂ x) = 2 ∧
      e₁ x ∈ sepJoinCx path3 path3Cx ∧ e₂ x ∈ sepJoinCx path3 path3Cx := by
    simp only [mem_sepJoinCx_path3]
    decide
  obtain ⟨a, haσ, rfl⟩ := Finset.covBy_iff_exists_insert.mp h.covBy
  have hσ : #σ = 1 := by
    have := hle _ h.upper_mem
    rw [card_insert_of_notMem haσ] at this
    have := (sepJoinCx path3 path3Cx).isRelLowerSet_faces h.lower_mem |>.1.card_pos
    omega
  obtain ⟨x, rfl⟩ := card_eq_one.mp hσ
  obtain ⟨hne, hx₁, hx₂, hc₁, hc₂, hm₁, hm₂⟩ := hedge x
  have h₁ := h.eq_lower_or_eq_upper hm₁ (singleton_subset_iff.mpr hx₁)
  have h₂ := h.eq_lower_or_eq_upper hm₂ (singleton_subset_iff.mpr hx₂)
  rcases h₁ with h₁ | h₁
  · rw [h₁, card_singleton] at hc₁
    omega
  rcases h₂ with h₂ | h₂
  · rw [h₂, card_singleton] at hc₂
    omega
  exact hne (h₁.trans h₂.symm)

/-- The hypothesis `Σ_f = Σ_{f ∪ {v}}` of `lemma_27` cannot be dropped. For the path `0 – 1 – 2`
and its clique complex `X`, `({0}, {0, 1})` is a free pair of `X`, `Σ_{{0}} ≠ Σ_{{0, 1}}`, and
`X^{*2}_{Δ̄}` does not collapse to `(X ∖ {{0}, {0, 1}})^{*2}_{Δ̄}`. -/
theorem lemma_27_example :
    (∀ s, s ∈ path3Cx ↔ s.Nonempty ∧ path3.IsClique (s : Set (Fin 3))) ∧
      path3Cx.IsFreePair {0} (insert 1 {0}) ∧
      sigmaF path3 path3Cx {0} ≠ sigmaF path3 path3Cx (insert 1 {0}) ∧
      ¬ (sepJoinCx path3 path3Cx).CollapsesTo
        (sepJoinCx path3 (deletion path3Cx {0})) := by
  refine ⟨mem_path3Cx_iff, ⟨(by decide : _ ∈ path3Faces), (by decide : _ ∈ path3Faces),
    by decide, ?_⟩, ?_, ?_⟩
  · intro ω hω h0
    change ω ∈ path3Faces at hω
    have : ∀ ω ∈ path3Faces, {0} ⊆ ω → ω = {0} ∨ ω = insert 1 {0} := by decide
    exact this ω hω h0
  · intro h
    have h2 : ({2} : Finset (Fin 3)) ∈ sigmaF path3 path3Cx {0} :=
      ⟨Or.inr (by decide : _ ∈ path3Faces), by unfold Sep; decide⟩
    rw [h] at h2
    exact absurd h2.2 (by unfold Sep; decide)
  · intro h
    rcases h.eq_or_exists_head with h | ⟨P, hP, -⟩
    · have hm : ({.inl 0} : Finset (Signed.Label (Fin 3))) ∈ sepJoinCx path3 path3Cx := by
        rw [mem_sepJoinCx_path3]
        decide
      rw [h, mem_sepJoinCx_deletion path3 (by decide)] at hm
      exact hm.2 true (by simp [part])
    · obtain ⟨σ, τ, hp, -⟩ := hP.exists_pair
      exact not_isFreePair_sepJoinCx_path3 σ τ hp

end Example

end RandomInvolution
