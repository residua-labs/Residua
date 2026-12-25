-- Host provenance is a canonical path rooted at the pinned repository;
-- neither a caller flag nor a lexical path grants runtime privileges.
def rtCheckedPath (root source : System.FilePath) : IO System.FilePath := do
  let parts := source.toString.splitOn "/"
  if source.isAbsolute || parts.any (fun p => p == "" || p == "." || p == ".." || p.contains '\\')
      || parts.take 2 != ["lib", "rt"] || source.extension != some "rsd" then
    throw (IO.userError "rsdc_runtime_primitive_scope")
  let base ← IO.FS.realPath root
  let directory ← IO.FS.realPath (base / "lib" / "rt")
  if directory != (base / "lib" / "rt").normalize then
    throw (IO.userError "rsdc_runtime_primitive_scope")
  let path ← IO.FS.realPath (base / source)
  if !path.toString.startsWith (directory.toString ++ "/") then
    throw (IO.userError "rsdc_runtime_primitive_scope")
  return path
