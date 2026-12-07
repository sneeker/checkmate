import Checkmate.Surface
import Checkmate.Diag

namespace Checkmate

partial def labels (ls : List String) : Syn → List Nat → Option (List String)
  | _, [] => some ls
  | .add _ _ _ e, 0 :: p => labels ls e p
  | .bind _ e₁ _, 0 :: p => labels ls e₁ p
  | .bind _ _ e₂, 1 :: p => labels ls e₂ p
  | .case _ z _ _, 0 :: p => labels ls z p
  | .case _ _ _ s, 1 :: p => labels ls s p
  | .group ds e, i :: p =>
    let ls := ds.map (·.2.1) ++ ls
    if i == ds.length then labels ls e p else ds[i]? >>= fun d => labels ls d.2.2.2 p
  | _, _ => none

def blame (s : Syn) (f : Fail) : String :=
  let x := ((labels [] s f.path).bind (·[f.label]?)).getD s!"#{f.label}"
  match f.kind with
  | .shape => "the target does not have the shape of the source"
  | .args => "arguments changed"
  | .size => "group sizes differ"
  | .unjoin => "a join point became a function"
  | .callJoin => s!"call {x}: {x} is a join point in the target, so the call must be a jump"
  | .notTail => s!"jump {x}: the call to {x} is not in tail position"
  | .notJoin => s!"jump {x}: {x} is still a function in the target"
  | .escape => s!"jump {x}: escapes the enclosing function body"
  | .jumpFn => s!"jump {x}: the source jumps to function {x}"

end Checkmate
