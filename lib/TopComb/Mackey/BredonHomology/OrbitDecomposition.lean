module

public import TopComb.Mackey.SpanAction

/-!
# Decomposition of the values of a Mackey functor over the orbits

For a Mackey functor `M` on finite `G`-sets (T. tom Dieck, *Transformation Groups*, de Gruyter
1987, II (9.2), (9.3), p. 162) and a finite `G`-set `S` with orbits `i_o : o → S`:

* `MackeyFunctor.pull_push_of_disjoint`: `i^* j_* = 0` for `G`-maps with disjoint images;
* `MackeyFunctor.eq_sum_orbits`: `x = Σ_o (i_o)_* (i_o)^* x` for `x ∈ M(S)`.

`FinGSet.subObj A` is an invariant subset `A` of a finite `G`-set as an object, with inclusion
`FinGSet.subIncl A`, and `FinGSet.orbitSub o` is an orbit as an invariant subset.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MulAction

namespace TopComb

universe u v

variable {G : Type u} [Group G]

namespace FinGSet

/-- The underlying map of a composite of morphisms of finite `G`-sets. -/
theorem toHom_comp_apply {S T U : Action FintypeCat.{u} G} (f : S ⟶ T) (g : T ⟶ U) (s : S.V) :
    BurnsideCat.toHom (f ≫ g) s = BurnsideCat.toHom g (BurnsideCat.toHom f s) :=
  rfl

variable {S : Action FintypeCat.{u} G}

/-- An invariant subset of a finite `G`-set as an object of `Action FintypeCat G`. -/
def subObj (A : SubMulAction G S.V) : Action FintypeCat.{u} G :=
  finObj G A

/-- The inclusion of an invariant subset. -/
def subIncl (A : SubMulAction G S.V) : subObj A ⟶ S :=
  homOf ⟨fun a => a.1, fun _ _ => rfl⟩

theorem subIncl_injective (A : SubMulAction G S.V) :
    Function.Injective (BurnsideCat.toHom (subIncl A)) :=
  fun _ _ h => Subtype.ext h

theorem range_subIncl (A : SubMulAction G S.V) :
    Set.range (BurnsideCat.toHom (subIncl A)) = (A : Set S.V) :=
  Subtype.range_coe

instance (A : SubMulAction G S.V) : Mono (subIncl A) :=
  injective_toHom_of_mono (subIncl_injective A)

/-- The corestriction of a `G`-map with values in an invariant subset. -/
def subLift {T : Action FintypeCat.{u} G} (f : T ⟶ S) (A : SubMulAction G S.V)
    (h : ∀ t, BurnsideCat.toHom f t ∈ A) : T ⟶ subObj A :=
  homOf ⟨fun t => ⟨BurnsideCat.toHom f t, h t⟩,
    fun g t => Subtype.ext (map_smul (BurnsideCat.toHom f) g t)⟩

@[simp]
theorem subLift_incl {T : Action FintypeCat.{u} G} (f : T ⟶ S) (A : SubMulAction G S.V)
    (h : ∀ t, BurnsideCat.toHom f t ∈ A) : subLift f A h ≫ subIncl A = f :=
  MackeyFunctor.hom_ext_toHom fun _ => rfl

/-- The inclusion between two invariant subsets. -/
def subOfLE {A B : SubMulAction G S.V} (h : ∀ s ∈ A, s ∈ B) : subObj A ⟶ subObj B :=
  subLift (subIncl A) B fun a => h _ a.2

@[simp]
theorem subOfLE_incl {A B : SubMulAction G S.V} (h : ∀ s ∈ A, s ∈ B) :
    subOfLE h ≫ subIncl B = subIncl A :=
  subLift_incl _ _ _

/-- The invariant subset of the points whose orbit lies in a set of orbits. -/
def orbitsSub (F : Set (orbitRel.Quotient G S.V)) : SubMulAction G S.V where
  carrier := {s | (Quotient.mk _ s : orbitRel.Quotient G S.V) ∈ F}
  smul_mem' g s hs := by
    have : (Quotient.mk _ (g • s) : orbitRel.Quotient G S.V) = Quotient.mk _ s :=
      Quotient.sound ⟨g, rfl⟩
    rw [Set.mem_ofPred_eq, this]
    exact hs

theorem mem_orbitsSub {F : Set (orbitRel.Quotient G S.V)} {s : S.V} :
    s ∈ orbitsSub F ↔ (Quotient.mk _ s : orbitRel.Quotient G S.V) ∈ F :=
  Iff.rfl

/-- An orbit as an invariant subset. -/
def orbitSub (o : orbitRel.Quotient G S.V) : SubMulAction G S.V :=
  orbitsSub {o}

theorem mem_orbitSub {o : orbitRel.Quotient G S.V} {s : S.V} :
    s ∈ orbitSub o ↔ (Quotient.mk _ s : orbitRel.Quotient G S.V) = o :=
  Iff.rfl

end FinGSet

namespace MackeyFunctor

open FinGSet

variable (M : MackeyFunctor.{u, v, u} G)

/-- `i^* j_* = 0` for `G`-maps `i`, `j` with disjoint images: the pullback is empty. -/
theorem pull_push_of_disjoint {A B Y : Action FintypeCat.{u} G} (i : A ⟶ Y) (j : B ⟶ Y)
    (hd : ∀ a b, BurnsideCat.toHom i a ≠ BurnsideCat.toHom j b) (w : M.obj B) :
    M.pull i (M.push j w) = 0 := by
  have hpb := IsPullback.of_hasPullback i j
  have hmk := DFunLike.congr_fun (M.mackey hpb) w
  simp only [AddMonoidHom.coe_comp, Function.comp_apply] at hmk
  rw [← hmk]
  have : IsEmpty (pullback i j).V := ⟨fun z => hd _ _ ((isPullback_iff_concrete hpb).1 z)⟩
  have := M.subsingleton_of_isEmpty (pullback i j)
  rw [Subsingleton.elim (M.pull (pullback.snd i j) w) 0, map_zero]

variable {S : Action FintypeCat.{u} G}

/-- The partial sums of the orbit decomposition. -/
theorem push_pull_orbitsSub [DecidableEq (orbitRel.Quotient G S.V)]
    (F : Finset (orbitRel.Quotient G S.V)) (x : M.obj S) :
    M.push (subIncl (orbitsSub (F : Set (orbitRel.Quotient G S.V))))
        (M.pull (subIncl (orbitsSub (F : Set (orbitRel.Quotient G S.V)))) x) =
      ∑ o ∈ F, M.push (subIncl (orbitSub o)) (M.pull (subIncl (orbitSub o)) x) := by
  induction F using Finset.induction_on with
  | empty =>
    have : IsEmpty (subObj (orbitsSub ((∅ : Finset (orbitRel.Quotient G S.V)) :
        Set (orbitRel.Quotient G S.V)))).V := ⟨fun s => by simpa using mem_orbitsSub.1 s.2⟩
    have := M.subsingleton_of_isEmpty (subObj (orbitsSub ((∅ : Finset (orbitRel.Quotient G S.V)) :
        Set (orbitRel.Quotient G S.V))))
    rw [Finset.sum_empty, Subsingleton.elim (M.pull _ x) 0, map_zero]
  | insert a F ha ih =>
    have h1 : ∀ s ∈ orbitSub a, s ∈ orbitsSub
        ((insert a F : Finset (orbitRel.Quotient G S.V)) : Set (orbitRel.Quotient G S.V)) :=
      fun s hs => by simp [mem_orbitsSub, mem_orbitSub.1 hs]
    have h2 : ∀ s ∈ orbitsSub (F : Set (orbitRel.Quotient G S.V)), s ∈ orbitsSub
        ((insert a F : Finset (orbitRel.Quotient G S.V)) : Set (orbitRel.Quotient G S.V)) :=
      fun s hs => by
        rw [mem_orbitsSub] at hs ⊢
        exact Finset.mem_coe.2 (Finset.mem_insert_of_mem (Finset.mem_coe.1 hs))
    have key := M.eq_push_pull_add_push_pull (subOfLE h1) (subOfLE h2)
      (fun p q h => Subtype.ext (congrArg (fun z => z.1) h))
      (fun p q h => Subtype.ext (congrArg (fun z => z.1) h)) ⟨?_, ?_⟩
      (M.pull (subIncl (orbitsSub
        ((insert a F : Finset (orbitRel.Quotient G S.V)) : Set (orbitRel.Quotient G S.V)))) x)
    · rw [key, map_add, ← M.push_comp_apply, ← M.push_comp_apply, ← M.pull_comp_apply,
        ← M.pull_comp_apply, subOfLE_incl, subOfLE_incl, ih, Finset.sum_insert ha]
    · rw [Set.disjoint_iff_forall_ne]
      rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩ h
      have h' : p.1 = q.1 := congrArg (fun z => z.1) h
      have hp := mem_orbitSub.1 p.2
      have hq := mem_orbitsSub.1 q.2
      rw [← h', hp] at hq
      exact ha hq
    · rw [codisjoint_iff_le_sup]
      rintro ⟨s, hs⟩ -
      rcases Finset.mem_insert.1 (Finset.mem_coe.1 (mem_orbitsSub.1 hs)) with h | h
      · exact Or.inl ⟨⟨s, h⟩, rfl⟩
      · exact Or.inr ⟨⟨s, h⟩, rfl⟩

/-- **Decomposition over the orbits**: `x = Σ_o (i_o)_* (i_o)^* x` for `x ∈ M(S)`, the sum over
the orbits `i_o : o → S` of a finite `G`-set. -/
theorem eq_sum_orbits [Fintype (orbitRel.Quotient G S.V)] (x : M.obj S) :
    x = ∑ o : orbitRel.Quotient G S.V,
      M.push (subIncl (orbitSub o)) (M.pull (subIncl (orbitSub o)) x) := by
  classical
  rw [← M.push_pull_orbitsSub Finset.univ x]
  have : IsIso (subIncl (orbitsSub ((Finset.univ : Finset (orbitRel.Quotient G S.V)) :
      Set (orbitRel.Quotient G S.V)))) := by
    refine ⟨subLift (𝟙 S) _ fun s => ?_, ?_, subLift_incl _ _ _⟩
    · simp [mem_orbitsSub]
    · exact hom_ext_toHom fun s => rfl
  rw [M.push_pull_of_isIso]

end MackeyFunctor

end TopComb
