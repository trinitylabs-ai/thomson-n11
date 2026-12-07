//! Pure-Rust reader for NumPy `.npy` / `.npz` archives and SciPy CSC/CSR sparse matrices.
//! Zero dependency on Python or NumPy.

use std::collections::HashMap;
use std::fs::File;
use std::io::Read;
use std::path::Path;
use zip::ZipArchive;

#[derive(Debug, Clone)]
pub enum NpyData {
    F64(Vec<f64>),
    I32(Vec<i32>),
    I64(Vec<i64>),
    U8(Vec<u8>),
    Str(Vec<String>),
}

#[derive(Debug, Clone)]
pub struct NpyArray {
    pub shape: Vec<usize>,
    pub data: NpyData,
}

impl NpyArray {
    pub fn as_f64(&self) -> Result<&[f64], String> {
        match &self.data {
            NpyData::F64(v) => Ok(v),
            other => Err(format!("expected f64 array, got {other:?}")),
        }
    }

    pub fn as_i32_slice(&self) -> Result<&[i32], String> {
        match &self.data {
            NpyData::I32(v) => Ok(v),
            other => Err(format!("expected i32 array, got {other:?}")),
        }
    }

    pub fn first_string(&self) -> Result<String, String> {
        match &self.data {
            NpyData::Str(v) => v.first().cloned().ok_or_else(|| "empty string array".to_string()),
            NpyData::U8(b) => Ok(std::str::from_utf8(b)
                .map_err(|e| format!("bad utf8 in S array: {e}"))?
                .trim_end_matches('\0')
                .to_string()),
            other => Err(format!("expected string array, got {other:?}")),
        }
    }

    pub fn as_usize_vec(&self) -> Result<Vec<usize>, String> {
        match &self.data {
            NpyData::I32(v) => Ok(v.iter().map(|&x| x as usize).collect()),
            NpyData::I64(v) => Ok(v.iter().map(|&x| x as usize).collect()),
            other => Err(format!("expected integer index array, got {other:?}")),
        }
    }
}

/// Parse a single `.npy` binary buffer (versions 1.0, 2.0, 3.0).
pub fn parse_npy(bytes: &[u8]) -> Result<NpyArray, String> {
    if bytes.len() < 10 || &bytes[0..6] != b"\x93NUMPY" {
        return Err("invalid .npy magic".to_string());
    }
    let major = bytes[6];
    let (header_len, data_start) = if major == 1 {
        let len = u16::from_le_bytes([bytes[8], bytes[9]]) as usize;
        (len, 10 + len)
    } else if major == 2 || major == 3 {
        let len = u32::from_le_bytes([bytes[8], bytes[9], bytes[10], bytes[11]]) as usize;
        (len, 12 + len)
    } else {
        return Err(format!("unsupported .npy version {major}"));
    };
    if bytes.len() < data_start {
        return Err("truncated .npy header".to_string());
    }
    let header_str = std::str::from_utf8(&bytes[data_start - header_len..data_start])
        .map_err(|e| format!("non-utf8 npy header: {e}"))?;

    let descr = extract_quoted_field(header_str, "'descr'")?;
    let shape = extract_shape(header_str)?;
    let count: usize = shape.iter().product();
    let payload = &bytes[data_start..];

    let data = match descr.as_str() {
        "<f8" | "=f8" => {
            if payload.len() != count * 8 {
                return Err(format!("f64 payload mismatch: {} vs {}", payload.len(), count * 8));
            }
            let mut v = Vec::with_capacity(count);
            for chunk in payload.chunks_exact(8) {
                v.push(f64::from_le_bytes(chunk.try_into().unwrap()));
            }
            NpyData::F64(v)
        }
        "<i4" | "=i4" => {
            if payload.len() != count * 4 {
                return Err(format!("i32 payload mismatch: {} vs {}", payload.len(), count * 4));
            }
            let mut v = Vec::with_capacity(count);
            for chunk in payload.chunks_exact(4) {
                v.push(i32::from_le_bytes(chunk.try_into().unwrap()));
            }
            NpyData::I32(v)
        }
        "<i8" | "=i8" => {
            if payload.len() != count * 8 {
                return Err(format!("i64 payload mismatch: {} vs {}", payload.len(), count * 8));
            }
            let mut v = Vec::with_capacity(count);
            for chunk in payload.chunks_exact(8) {
                v.push(i64::from_le_bytes(chunk.try_into().unwrap()));
            }
            NpyData::I64(v)
        }
        "|S3" | "|u1" | "|b1" => NpyData::U8(payload.to_vec()),
        s if s.starts_with("|S") => {
            let width: usize = s[2..].parse().map_err(|e| format!("bad |S dtype {s}: {e}"))?;
            if payload.len() != count * width {
                return Err(format!("|S payload mismatch: {} vs {}", payload.len(), count * width));
            }
            let mut v = Vec::with_capacity(count);
            for chunk in payload.chunks_exact(width) {
                let st = std::str::from_utf8(chunk)
                    .map_err(|e| format!("bad ascii in {s}: {e}"))?
                    .trim_end_matches('\0')
                    .to_string();
                v.push(st);
            }
            NpyData::Str(v)
        }
        s if s.starts_with("<U") || s.starts_with("=U") => {
            let chars_per_elem: usize = s[2..].parse().map_err(|e| format!("bad <U dtype {s}: {e}"))?;
            let byte_width = chars_per_elem * 4;
            if payload.len() != count * byte_width {
                return Err(format!("<U payload mismatch: {} vs {}", payload.len(), count * byte_width));
            }
            let mut v = Vec::with_capacity(count);
            for chunk in payload.chunks_exact(byte_width) {
                let mut st = String::new();
                for cbytes in chunk.chunks_exact(4) {
                    let cp = u32::from_le_bytes(cbytes.try_into().unwrap());
                    if cp != 0 {
                        if let Some(ch) = char::from_u32(cp) {
                            st.push(ch);
                        }
                    }
                }
                v.push(st);
            }
            NpyData::Str(v)
        }
        other => return Err(format!("unsupported npy dtype: {other}")),
    };

    Ok(NpyArray { shape, data })
}

fn extract_quoted_field(header: &str, key: &str) -> Result<String, String> {
    let idx = header.find(key).ok_or_else(|| format!("missing {key} in npy header: {header}"))?;
    let rest = &header[idx + key.len()..];
    let colon = rest.find(':').ok_or_else(|| format!("missing ':' after {key}"))?;
    let rest = rest[colon + 1..].trim_start();
    let quote = rest.chars().next().ok_or("empty field")?;
    if quote != '\'' && quote != '"' {
        return Err(format!("expected quote for {key}, got {rest}"));
    }
    let inner = &rest[1..];
    let end = inner.find(quote).ok_or("unterminated quote")?;
    Ok(inner[..end].to_string())
}

fn extract_shape(header: &str) -> Result<Vec<usize>, String> {
    let key = "'shape'";
    let idx = header.find(key).ok_or_else(|| format!("missing shape in npy header: {header}"))?;
    let rest = &header[idx + key.len()..];
    let open = rest.find('(').ok_or("missing '(' in shape")?;
    let close = rest[open + 1..].find(')').ok_or("missing ')' in shape")?;
    let inner = rest[open + 1..open + 1 + close].trim();
    if inner.is_empty() {
        return Ok(vec![]);
    }
    let mut dims = Vec::new();
    for part in inner.split(',') {
        let p = part.trim();
        if p.is_empty() {
            continue;
        }
        dims.push(p.parse::<usize>().map_err(|e| format!("bad shape dim {p}: {e}"))?);
    }
    Ok(dims)
}

/// Read only selected `.npy` keys from a `.npz` archive (skips large unused arrays).
pub fn load_npz_keys(path: &Path, keys: &[&str]) -> Result<HashMap<String, NpyArray>, String> {
    let file = File::open(path).map_err(|e| format!("open {}: {e}", path.display()))?;
    let mut archive = ZipArchive::new(file).map_err(|e| format!("zip {}: {e}", path.display()))?;
    let mut out = HashMap::new();
    for &k in keys {
        let entry_name = format!("{k}.npy");
        if let Ok(mut entry) = archive.by_name(&entry_name) {
            let mut buf = Vec::new();
            entry.read_to_end(&mut buf).map_err(|e| format!("read {entry_name}: {e}"))?;
            let arr = parse_npy(&buf).map_err(|e| format!("parse {entry_name} in {}: {e}", path.display()))?;
            out.insert(k.to_string(), arr);
        }
    }
    Ok(out)
}

/// Read all `.npy` arrays from a `.npz` archive (keys stripped of `.npy`).
pub fn load_npz(path: &Path) -> Result<HashMap<String, NpyArray>, String> {
    let file = File::open(path).map_err(|e| format!("open {}: {e}", path.display()))?;
    let mut archive = ZipArchive::new(file).map_err(|e| format!("zip {}: {e}", path.display()))?;
    let mut out = HashMap::new();
    for i in 0..archive.len() {
        let mut entry = archive.by_index(i).map_err(|e| format!("zip entry: {e}"))?;
        let name = entry.name().to_string();
        if !name.ends_with(".npy") {
            continue;
        }
        let mut buf = Vec::new();
        entry.read_to_end(&mut buf).map_err(|e| format!("read {name}: {e}"))?;
        let arr = parse_npy(&buf).map_err(|e| format!("parse {name} in {}: {e}", path.display()))?;
        let key = name.trim_end_matches(".npy").to_string();
        out.insert(key, arr);
    }
    Ok(out)
}

/// SciPy sparse matrix stored in CSC format (converted from CSR if needed).
#[derive(Debug)]
pub struct CscMatrix {
    pub nrows: usize,
    pub ncols: usize,
    pub col_ptr: Vec<usize>,
    pub row_idx: Vec<usize>,
    pub data: Vec<f64>,
}

impl CscMatrix {
    /// Load a SciPy `save_npz` sparse matrix (supports both `csc` and `csr` formats).
    pub fn load_scipy_npz(path: &Path) -> Result<Self, String> {
        let map = load_npz(path)?;
        let fmt_bytes = match &map.get("format").ok_or("missing format in sparse npz")?.data {
            NpyData::U8(b) => b.clone(),
            _ => return Err("unexpected format dtype".to_string()),
        };
        let fmt_str = std::str::from_utf8(&fmt_bytes).unwrap_or("").trim_end_matches('\0');
        let shape = map.get("shape").ok_or("missing shape")?.as_usize_vec()?;
        if shape.len() != 2 {
            return Err(format!("expected 2D shape, got {shape:?}"));
        }
        let (nrows, ncols) = (shape[0], shape[1]);
        let data = map.get("data").ok_or("missing data")?.as_f64()?.to_vec();
        let indices = map.get("indices").ok_or("missing indices")?.as_usize_vec()?;
        let indptr = map.get("indptr").ok_or("missing indptr")?.as_usize_vec()?;

        if fmt_str == "csc" {
            Ok(CscMatrix { nrows, ncols, col_ptr: indptr, row_idx: indices, data })
        } else if fmt_str == "csr" {
            // Convert CSR -> CSC
            let mut counts = vec![0usize; ncols];
            for &c in &indices {
                counts[c] += 1;
            }
            let mut col_ptr = vec![0usize; ncols + 1];
            for c in 0..ncols {
                col_ptr[c + 1] = col_ptr[c] + counts[c];
            }
            let nnz = data.len();
            let mut row_idx = vec![0usize; nnz];
            let mut csc_data = vec![0.0f64; nnz];
            let mut cursor = col_ptr[..ncols].to_vec();
            for r in 0..nrows {
                for p in indptr[r]..indptr[r + 1] {
                    let c = indices[p];
                    let dst = cursor[c];
                    row_idx[dst] = r;
                    csc_data[dst] = data[p];
                    cursor[c] += 1;
                }
            }
            Ok(CscMatrix { nrows, ncols, col_ptr, row_idx, data: csc_data })
        } else {
            Err(format!("unsupported sparse matrix format: {fmt_str:?}"))
        }
    }
}
