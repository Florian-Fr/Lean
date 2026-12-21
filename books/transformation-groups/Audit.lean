module

import TomDieck

/-! The root module `TomDieck` builds with all chapter and section modules. The statements and
their axioms are checked module by module in the files `AuditChapter*.lean` of this folder, one
for each section module: each `#print axioms` is guarded to list only axioms among Lean's three
standard ones. -/
