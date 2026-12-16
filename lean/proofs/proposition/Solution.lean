import Target

variable {G : Type} [Group G]

def gmWalk (l : List G) : ℕ → G
  | 0 => 1
  | k+1 => l.headD 1 * gmWalk (l.rotate 1) k
termination_by k => k

lemma gmAdd (l : List G) (i j : ℕ) :
    gmWalk l (i+j) = gmWalk l i * gmWalk (l.rotate i) j := by
  induction i generalizing l with
  | zero => simp [gmWalk]
  | succ i ih =>
    rw [Nat.succ_add, gmWalk, gmWalk, ih, List.rotate_rotate, Nat.add_comm 1, mul_assoc]

lemma gmPrefix (l t : List G) : gmWalk (l ++ t) l.length = l.prod := by
  induction l generalizing t with
  | nil => simp [gmWalk]
  | cons a l ih =>
    rw [List.length_cons, gmWalk]
    simpa [List.append_assoc] using congrArg (a * ·) (ih (t ++ [a]))

lemma gmLoop (l : List G) (k : ℕ) (h : l.rotate k = l) (m : ℕ) :
    gmWalk l (k*m) = gmWalk l k ^ m := by
  induction m with
  | zero => simp [gmWalk]
  | succ m ih =>
    rw [Nat.mul_succ, Nat.add_comm, gmAdd, h, ih, pow_succ']

lemma gmUnique (l : List G) (hc : (Nat.card G).Coprime l.length) (hp : l.prod = 1)
    (i j : ℕ) (h : l.rotate i = l.rotate j) : gmWalk l i = gmWalk l j := by
  obtain ⟨k,hk⟩ := List.IsRotated.symm (show l.IsRotated (l.rotate j) from ⟨j,rfl⟩)
  have aux (t : ℕ) (ht : l.rotate t = l) : gmWalk l t = 1 := by
    apply (powCoprime hc).injective
    change gmWalk l t ^ l.length = (1 : G) ^ l.length
    rw [← gmLoop l t ht, Nat.mul_comm, gmLoop l _ l.rotate_length]
    have hh : gmWalk l l.length = 1 := by simpa [hp] using gmPrefix l []
    rw [hh, one_pow, one_pow]
  have hi := aux (i+k) (by rw [← List.rotate_rotate,h,hk])
  have hj := aux (j+k) (by rw [← List.rotate_rotate,hk])
  rw [gmAdd,h] at hi
  rw [gmAdd] at hj
  exact mul_right_cancel (hi.trans hj.symm)

noncomputable def gmRep (l : List G) := Classical.choose
  (show ∃ t, l.IsRotated t from ⟨l,List.IsRotated.refl l⟩)

lemma gmRepSpec (l : List G) : l.IsRotated (gmRep l) :=
  Classical.choose_spec (show ∃ t, l.IsRotated t from ⟨l,List.IsRotated.refl l⟩)

lemma gmRepEq {l t : List G} (h : l.IsRotated t) : gmRep l = gmRep t := by
  have e : List.IsRotated l = List.IsRotated t :=
    funext fun _ => propext ⟨h.symm.trans, h.trans⟩
  have aux (p q : List G → Prop) (hp : ∃ x, p x) (hq : ∃ x, q x) (he : p = q) :
      Classical.choose hp = Classical.choose hq := by subst q; rfl
  unfold gmRep
  apply aux
  exact e

noncomputable def gmIndex (l : List G) := Classical.choose (gmRepSpec l)
lemma gmSpec (l : List G) : l.rotate (gmIndex l) = gmRep l :=
  Classical.choose_spec (gmRepSpec l)

noncomputable def gmPath (l : List G) := gmWalk l (gmIndex l)

lemma gmPathStep (x : G) (l : List G) (hc : (Nat.card G).Coprime (x::l).length)
    (hp : (x::l).prod = 1) :
    gmPath (x::l) = x * gmPath (l ++ [x]) := by
  have h : (x::l).rotate 1 = l ++ [x] := by simp
  have hh : (x::l).rotate (gmIndex (x::l)) = (x::l).rotate (gmIndex (l ++ [x]) + 1) := by
    rw [Nat.add_comm, ← List.rotate_rotate, h, gmSpec, gmSpec]
    exact gmRepEq ⟨1,h⟩
  unfold gmPath
  rw [gmUnique _ hc hp _ _ hh, gmWalk, h]
  rfl

def gmTwist (a : G) : List G → List G
  | [] => []
  | x::l => (a*x) :: gmTwist (x⁻¹*a*x) l

lemma gmLen (a : G) (l : List G) : (gmTwist a l).length = l.length := by
  induction l generalizing a with
  | nil => rfl
  | cons x l ih => simp [gmTwist, ih]

lemma gmUndo (a : G) (l : List G) : gmTwist a⁻¹ (gmTwist a l) = l := by
  induction l generalizing a with
  | nil => rfl
  | cons x l ih =>
    have h : (a*x)⁻¹*a⁻¹*(a*x) = (x⁻¹*a*x)⁻¹ := by group
    rw [gmTwist, gmTwist, h, ih, inv_mul_cancel_left]

lemma gmProduct (a : G) (l : List G) : (gmTwist a l).prod = a ^ l.length * l.prod := by
  induction l generalizing a with
  | nil => simp [gmTwist]
  | cons x l ih =>
    rw [gmTwist, List.prod_cons, ih, List.length_cons, List.prod_cons,
      show x⁻¹*a*x = MulAut.conj x⁻¹ a by simp, ← map_pow, MulAut.conj_apply, pow_succ']
    group

lemma gmAppend (a : G) (l t : List G) :
    gmTwist a (l ++ t) = gmTwist a l ++ gmTwist (l.prod⁻¹ * a * l.prod) t := by
  induction l generalizing a with
  | nil => simp [gmTwist]
  | cons x l ih => simp [gmTwist, ih, mul_assoc]

noncomputable def gmParam (g : G) (l : List G) := gmPath l * g * (gmPath l)⁻¹

noncomputable def gmBuild (g : G) (l : List G) := gmTwist (gmParam g l) l

lemma gmStep (g : G) (x : G) (l : List G) (hc : (Nat.card G).Coprime (x::l).length)
    (hp : (x::l).prod = 1) :
    gmBuild g (l ++ [x]) = (gmBuild g (x::l)).rotate 1 := by
  let a := gmParam g (x::l)
  have h : gmParam g (l ++ [x]) = x⁻¹*a*x := by
    unfold a gmParam
    rw [gmPathStep x l hc hp]
    group
  have hl : l.prod = x⁻¹ := by
    rw [List.prod_cons] at hp
    exact eq_inv_of_mul_eq_one_right hp
  have ht : l.prod⁻¹*(x⁻¹*a*x)*l.prod = a := by rw [hl]; group
  change gmTwist (gmParam g (l ++ [x])) (l ++ [x]) = (gmTwist a (x::l)).rotate 1
  rw [h, gmAppend, ht, gmTwist]
  simp [gmTwist]

lemma gmRotate (g : G) (l : List G) (hc : (Nat.card G).Coprime l.length)
    (hp : l.prod = 1) (k : ℕ) :
    (l.rotate k).prod = 1 ∧ gmBuild g (l.rotate k) = (gmBuild g l).rotate k := by
  induction k generalizing l with
  | zero => simp [hp]
  | succ k ih =>
    cases l with
    | nil => simp [gmBuild,gmTwist]
    | cons x l =>
      have he : (x::l).rotate 1 = l ++ [x] := by simp
      have hp' : (l ++ [x]).prod = 1 := by
        simp only [List.prod_cons] at hp
        simp [show l.prod = x⁻¹ from eq_inv_of_mul_eq_one_right hp]
      have h := ih (l ++ [x]) (by simpa using hc) hp'
      rw [Nat.add_comm, ← List.rotate_rotate, he, ← List.rotate_rotate, ← gmStep g x l hc hp]
      exact h

abbrev gmId (G : Type) [Group G] (n : ℕ) := {l : List G // l.length = n ∧ l.prod = 1}
abbrev gmWord (G : Type) (n : ℕ) := {l : List G // l.length = n}

noncomputable def gmOut {n : ℕ} (z : G × gmId G n) : gmWord G n :=
  ⟨gmBuild z.1 z.2.val, (gmLen _ _).trans z.2.property.1⟩

lemma gmBij {n : ℕ} (hc : (Nat.card G).Coprime n) :
    Function.Bijective (gmOut (G := G) (n := n)) := by
  constructor
  · rintro ⟨a,⟨l,hl,hp⟩⟩ ⟨b,⟨t,ht,hq⟩⟩ he
    have h : gmTwist (gmParam a l) l = gmTwist (gmParam b t) t := congrArg Subtype.val he
    have h1 := congrArg List.prod h
    rw [gmProduct,gmProduct,hp,hq,hl,ht,mul_one,mul_one] at h1
    have h2 : gmParam a l = gmParam b t := (powCoprime hc).injective h1
    rw [h2] at h
    have h3 := congrArg (gmTwist (gmParam b t)⁻¹) h
    rw [gmUndo,gmUndo] at h3
    subst t
    unfold gmParam at h2
    have hab := mul_left_cancel (mul_right_cancel h2)
    subst b
    rfl
  · rintro ⟨w,hw⟩
    let a := (powCoprime hc).symm w.prod
    have ha : a ^ n = w.prod := (powCoprime hc).apply_symm_apply _
    let l := gmTwist a⁻¹ w
    have hl : l.length = n := (gmLen _ _).trans hw
    have hp : l.prod = 1 := by
      unfold l
      rw [gmProduct,hw,inv_pow,ha,inv_mul_cancel]
    let g := (gmPath l)⁻¹ * a * gmPath l
    refine ⟨(g,⟨l,hl,hp⟩), Subtype.ext ?_⟩
    change gmTwist (gmParam g l) l = w
    have h : gmParam g l = a := by unfold gmParam g; group
    rw [h]
    simpa only [inv_inv] using gmUndo a⁻¹ w



theorem wishpool_solution : wishpool_target_prop := by
  intro G _ _ n _ hc
  let E := Equiv.ofBijective gmOut (gmBij (G := G) hc)
  refine ⟨E.symm, ?_⟩
  intro w v k hv
  let z := E.symm w
  have hz : gmBuild z.1 z.2.val = w.val := congrArg Subtype.val (E.apply_symm_apply w)
  have h := gmRotate z.1 z.2.val (by rw [z.2.property.1]; exact hc) z.2.property.2 k
  let y : G × gmId G n := (z.1, ⟨z.2.val.rotate k, by rw [List.length_rotate,z.2.property.1], h.1⟩)
  have hy : E y = v := by
    apply Subtype.ext
    change gmBuild z.1 (z.2.val.rotate k) = v.val
    rw [h.2, hz, hv]
  have he : E.symm v = y := by rw [← hy, E.symm_apply_apply]
  rw [he]
  exact ⟨rfl,rfl⟩
